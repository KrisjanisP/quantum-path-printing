module

public import PathPrinting.CutPolicy
public import PathPrinting.OracleAdapter
public import PathPrinting.ComponentBounds

@[expose] public section
noncomputable section
namespace PathPrinting.Forest
open Physical SeedWalk SimpleGraph Hash
variable {V : Type} [Fintype V] {G F : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {T a : ℕ} {c : V → ℕ} {A : Search F}

namespace CutPlan
variable (Q : CutPlan G)

abbrev PolicyData := Option (Q.CutTape × Q.Levels × Option (Sym2 V))

/-- Fixed conversion of a torus point into a hash seed, followed by
the mutable fields. A missing word is the unfiltered terminal scan. -/
structure Policy where
  packing : Packing (halfSeed (Fintype.card V)) Q.r
  data : Q.PolicyData
  standard : ∀ hu : 0 < Nat.clog 2 (Fintype.card V),
    HEq packing (tapeLayouts (Fintype.card V) hu).1

def scanHit (e : Packing (halfSeed (Fintype.card V)) Q.r) (w : Q.CutTape)
    (L : Q.Levels) (z : Sym2 V) : Bool :=
  (List.finRange Q.L).any fun k =>
    decide ((Q.rank (Hash.hash (seeds e w k) (Q.label z))).val < 2^Q.r / Q.h (L k))

theorem scanHit_iff (e : Packing (halfSeed (Fintype.card V)) Q.r) (w : Q.CutTape)
    (L : Q.Levels) (z : Sym2 V) : Q.scanHit e w L z = true ↔ Q.fires (seeds e w) L z := by
  simp [scanHit,fires,hit,bucket,threshold]

variable {Q}

/-- An oracle reply supplies an original graph edge. Filtering it needs
no fresh adjacency decision, including for the outside-component test. -/
def Policy.keep (D : Q.Policy) (x y : V) : Bool := by
  classical
  exact match D.data with
  | none => true
  | some (w,L,skip) => !Q.scanHit D.packing w L s(x,y) && decide (some s(x,y) ≠ skip)

theorem Policy.symmetric (D : Q.Policy) (x y : V) : D.keep x y = D.keep y x := by
  unfold keep
  rw [show s(x,y) = s(y,x) from Sym2.eq_swap]

def Source.policy {σ : Q.Seeds} (h : Q.Source σ) (L : Q.Levels)
    (skip : Option (Sym2 V)) : Q.Policy := ⟨h.packing,some (h.word,L,skip),h.standard⟩

theorem Source.keep_iff {σ : Q.Seeds} (h : Q.Source σ) (L : Q.Levels)
    (skip : Option (Sym2 V)) (x y : V) :
    (h.policy L skip).keep x y = true ↔
      ¬Q.fires σ L s(x,y) ∧ some s(x,y) ≠ skip := by
  classical
  simp only [policy,Policy.keep,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  rw [← Bool.not_eq_true,scanHit_iff,← h.generated]

theorem Source.root {σ : Q.Seeds} (h : Q.Source σ) :
    Adapter.Keeps G (G.deleteEdges (Q.cuts σ 0 ∅)) (h.policy (fun _ => 0) none).keep := by
  intro x y he
  rw [h.keep_iff]
  simp [deleteEdges_adj,he,fires,cuts]

end CutPlan

namespace Site
variable (l : Site (scheme p T a) c A)

def policy (drop : Bool) (skip : Option (Sym2 V)) : (scheme p T a).Policy :=
  l.source.policy (l.scene.levels drop) skip

theorem keep_iff (hn : 4 ≤ Nat.clog 2 (Fintype.card V)) (drop : Bool)
    (skip : Option (Sym2 V)) {x y : V} (he : G.Adj x y) :
    (l.policy drop skip).keep x y = true ↔
      (F.Adj x y ∧ (drop = true → A.P s(x,y) ≠ true)) ∧ some s(x,y) ≠ skip := by
  rw [policy,l.source.keep_iff,l.scene.adj_iff hn drop he]

theorem keep (hn : 4 ≤ Nat.clog 2 (Fintype.card V)) :
    Adapter.Keeps G F (l.policy false none).keep := by
  intro x y he
  simp [l.keep_iff hn _ _ he]

theorem delete (hn : 4 ≤ Nat.clog 2 (Fintype.card V)) (e : Sym2 V) :
    Adapter.Keeps G (F.deleteEdges {e}) (l.policy false (some e)).keep := by
  intro x y he
  simp [l.keep_iff hn _ _ he,deleteEdges_adj]

def removal : Option F.edgeSet → (scheme p T a).Policy
  | none => l.policy true none
  | some e => l.policy false (some e.val)

theorem remove (hn : 4 ≤ Nat.clog 2 (Fintype.card V)) (e : Option F.edgeSet) :
    Adapter.Keeps G (A.remove e) (l.removal e).keep := by
  cases e with
  | some e => exact l.delete hn e.val
  | none =>
    intro x y he
    rw [removal,l.keep_iff hn _ _ he]
    simp [Search.remove,deleteEdges_adj]

end Site
end PathPrinting.Forest
