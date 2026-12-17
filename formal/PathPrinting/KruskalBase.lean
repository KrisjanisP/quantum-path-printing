module

public import PathPrinting.BlockSize

@[expose] public section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {key : Sym2 V → ℕ} {a b : V} {k l : ℕ}

def below (G : SimpleGraph V) (key : Sym2 V → ℕ) (k : ℕ) :=
  G.deleteEdges {e | k ≤ key e}

def tree (G : SimpleGraph V) (key : Sym2 V → ℕ) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬ (below G key (key s(a,b))).Reachable a b
  symm := ⟨by
    intro a b h
    refine ⟨h.1.symm, ?_⟩
    rw [show s(b,a) = s(a,b) from Sym2.eq_swap]
    exact fun hr => h.2 hr.symm⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

@[simp] theorem below_adj :
    (below G key k).Adj a b ↔ G.Adj a b ∧ key s(a,b) < k := by
  simp [below]

theorem below_le (G : SimpleGraph V) (key : Sym2 V → ℕ) (k : ℕ) :
    below G key k ≤ G :=
  G.deleteEdges_le _

theorem below_mono (G : SimpleGraph V) (key : Sym2 V → ℕ) (h : k ≤ l) :
    below G key k ≤ below G key l := by
  intro a b hab
  obtain ⟨ha, hk⟩ := below_adj.mp hab
  exact below_adj.mpr ⟨ha, hk.trans_le h⟩

theorem tree_le (G : SimpleGraph V) (key : Sym2 V → ℕ) : tree G key ≤ G :=
  fun _ _ h => h.1

theorem tree_below (G : SimpleGraph V) (key : Sym2 V → ℕ) (k : ℕ) :
    tree (below G key k) key = below (tree G key) key k := by
  ext a b
  rw [below_adj]
  change ((below G key k).Adj a b ∧
      ¬ (below (below G key k) key (key s(a,b))).Reachable a b) ↔
    (G.Adj a b ∧ ¬ (below G key (key s(a,b))).Reachable a b) ∧ key s(a,b) < k
  rw [below_adj]
  have shrink (h : key s(a,b) < k) :
      below (below G key k) key (key s(a,b)) = below G key (key s(a,b)) := by
    ext u v
    simp only [below_adj]
    exact ⟨fun ⟨⟨hadj, _⟩, huv⟩ => ⟨hadj, huv⟩,
      fun ⟨hadj, huv⟩ => ⟨⟨hadj, huv.trans h⟩, huv⟩⟩
  exact ⟨fun ⟨⟨hab, hk⟩, hn⟩ => ⟨⟨hab, shrink hk ▸ hn⟩, hk⟩,
    fun ⟨⟨hab, hn⟩, hk⟩ => ⟨⟨hab, hk⟩, (shrink hk).symm ▸ hn⟩⟩

theorem reach :
    (below (tree G key) key k).Reachable a b ↔ (below G key k).Reachable a b := by
  refine ⟨Reachable.mono (deleteEdges_mono (tree_le G key)), ?_⟩
  induction k using Nat.strong_induction_on generalizing a b with
  | _ k ih =>
    have replace {u v : V} (huv : (below G key k).Adj u v) :
        (below (tree G key) key k).Reachable u v := by
      obtain ⟨hadj, hk⟩ := below_adj.mp huv
      by_cases hr : (below G key (key s(u,v))).Reachable u v
      · exact Reachable.mono (below_mono (tree G key) key hk.le) (ih _ hk hr)
      · exact (below_adj.mpr ⟨show (tree G key).Adj u v from ⟨hadj, hr⟩, hk⟩).reachable
    rintro ⟨p⟩
    induction p with
    | nil => exact Reachable.rfl
    | cons h _ ihp => exact (replace h).trans ihp

end PathPrinting.Blocks.Kruskal
