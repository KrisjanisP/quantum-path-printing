module

public import PathPrinting.TreeFinish
public import PathPrinting.TreeRepeat
public import PathPrinting.Reindex

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Paid Confidence

section Draws
variable {X Y E : Type}

/-- The first measurement has no access to the second seed. We
still draw that seed if the measurement has already rejected. -/
def stage (p : Paid X) (q : Paid Y) (pick : X → Paid E) : Paid (X × Y × E) :=
  p.seq fun a => (pick a).seq fun e => q.send fun b => (a,b,e)

def seeds (p : Paid X) (q : Paid Y) : PMF (X × Y) :=
  p.bind fun a => q.map fun b => (a.1,b.1)

theorem stage_seeds (p : Paid X) (q : Paid Y) (pick : X → Paid E) :
    (stage p q pick).map (fun z => (z.1.1,z.1.2.1)) = seeds p q := by
  simp only [stage,seeds,seq,send,PMF.map_bind,PMF.map_comp,Function.comp_def,PMF.bind_const]

/-- The order failure term γ is unconditional. The adaptive event C
is tested on a fresh second seed after observing the step. -/
theorem stage_meets {p : Paid X} {q : Paid Y} {pick : X → Paid E}
    {S : X → Prop} {P : X → E → Prop} {C : X → E → Y → Prop} {G : X × Y → Prop}
    {u v t α β δ γ : ℝ} (hd : 0 ≤ δ) (hb : 0 ≤ β) (hp : Meets p S u α)
    (hs : ∀ a, S a → Meets (pick a) (P a) t δ)
    (hq : ∀ a, S a → ∀ e, P a e → Meets q (C a e) v β)
    (hg : miss (seeds p q) G ≤ γ) :
    Meets (stage p q pick)
      (fun z => S z.1 ∧ P z.1 z.2.2 ∧ C z.1 z.2.2 z.2.1 ∧ G (z.1,z.2.1))
      (u+(t+v)) (α+(δ+β)+γ) := by
  let r := stage p q pick
  let good (z : X × Y × E) := S z.1 ∧ P z.1 z.2.2 ∧ C z.1 z.2.2 z.2.1
  have h : Meets r good (u+(t+v)) (α+(δ+β)) := by
    apply hp.seq (add_nonneg hd hb)
    intro a ha
    apply (hs a ha).seq hb
    intro e he
    exact (hq a ha e he).send fun _ h => ⟨ha,he,h⟩
  let U := {z : (X × Y × E) × ℕ | ¬ (good z.1 ∧ (z.2:ℝ) ≤ u+(t+v))}
  let V := {z : (X × Y × E) × ℕ | ¬ G (z.1.1,z.1.2.1)}
  have hk : chance r V ≤ γ := by
    rw [← stage_seeds p q pick,miss,PMF.toOuterMeasure_map_apply] at hg
    exact hg
  apply le_trans _ ((chance_union r U V).trans (add_le_add h hk))
  apply chance_mono
  intro z
  simp only [Set.mem_ofPred,Set.mem_union,U,V,good]
  tauto
end Draws

/-- Threshold on the full key, including endpoint fields. -/
structure Deck (V : Type) where
  key : Sym2 V → ℕ
  limit : ℕ

variable {V : Type}

def Deck.graph (a : Deck V) (G : SimpleGraph V) := below G a.key a.limit

theorem Deck.sub (a : Deck V) (G : SimpleGraph V) : a.graph G ≤ G :=
  below_le _ _ _

structure Extends (a b : Deck V) : Prop where
  larger : a.limit ≤ b.limit
  same : ∀ e, a.key e < a.limit → a.key e = b.key e
  late : ∀ e, a.limit ≤ a.key e → a.limit ≤ b.key e

theorem Extends.keep {a b : Deck V} (h : Extends a b) (G : SimpleGraph V) :
    tree (a.graph G) a.key ≤ tree (b.graph G) b.key := by
  apply restore
  · ext x y
    simp only [Deck.graph,below_adj]
    constructor
    · rintro ⟨he,hk⟩
      rw [← h.same _ hk]
      exact ⟨⟨he,hk.trans_le h.larger⟩,hk⟩
    · exact fun ⟨⟨he,_⟩,hk⟩ => ⟨he,lt_of_not_ge (mt (h.late _) hk.not_ge)⟩
  · intro e he
    rw [below,edgeSet_deleteEdges] at he
    exact h.same _ (lt_of_not_ge he.2)

end PathPrinting.Blocks.Kruskal
