module

public import PathPrinting.Cuts
public import PathPrinting.QueryBudget

@[expose] public section

namespace PathPrinting.Forest.CutPlan

open SimpleGraph
open scoped PathPrinting.GraphFlow

variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : CutPlan G)

theorem inside_mass (hQ : Q.Valid) {σ : Q.Seeds} (hs : Q.Safe σ)
    {i : ℕ} {D : Finset (Fin Q.L)} {S : Set (Sym2 V)} {x y : V}
    {p : G.Walk x y} (hp : Q.Piece σ i D S p) (A : Search (G.deleteEdges S))
    (hc : ∀ v, 1 ≤ A.c v) (hw : ∑ v, A.c v ≤ 2*(Fintype.card V)^2)
    (hports : ∀ v, ports G v ≤ A.c v) (hb : Q.H i ≤ A.H)
    (hk : 5 + A.b + Nat.clog 2 (Fintype.card V) ≤ A.K) : A.Valid := by
  classical
  have hport : ∀ v, ports (G.deleteEdges S) v ≤ ports G v := by
    intro v
    unfold ports
    apply Finset.card_le_card_of_injOn
      (fun e : (G.deleteEdges S).edgeSet =>
        (⟨e.val, (edgeSet_subset_edgeSet.mpr (G.deleteEdges_le S)) e.property⟩ : G.edgeSet))
    · intro e he
      simpa using he
    · intro e he f hf hef
      exact Subtype.ext (congrArg (fun z : G.edgeSet => z.val) hef)
  apply A.valid_of_mass (IsAcyclic.anti (G.deleteEdges_le S) hQ.forest) hc
    (fun v => (hport v).trans (hports v)) hw ?_ hk
  intro a ha b hr
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  refine ⟨w.bypass, w.bypass_isPath, ?_⟩
  have hd : (G.deleteEdges S).dist a b < Q.H i := (hs p hp).2.2 a b hr
  have hlen : w.bypass.length ≤ A.H :=
    w.length_bypass_le_length.trans (hw ▸ (Nat.le_of_lt hd).trans hb)
  exact_mod_cast hlen

theorem inside_valid (hQ : Q.Valid) {σ : Q.Seeds} (hs : Q.Safe σ)
    {i : ℕ} {D : Finset (Fin Q.L)} {S : Set (Sym2 V)} {x y : V}
    {p : G.Walk x y} (hp : Q.Piece σ i D S p) (A : Search (G.deleteEdges S))
    (hc : ∀ v, 1 ≤ A.c v) (hc' : ∀ v, A.c v ≤ Fintype.card V)
    (hports : ∀ v, ports G v ≤ A.c v) (hb : Q.H i ≤ A.H)
    (hk : 5 + A.b + Nat.clog 2 (Fintype.card V) ≤ A.K) : A.Valid := by
  classical
  apply Q.inside_mass hQ hs hp A hc ?_ hports hb hk
  have hs : (∑ v, A.c v) ≤ (Fintype.card V)^2 := by
    calc
      (∑ v, A.c v) ≤ ∑ _v : V, Fintype.card V := Finset.sum_le_sum (fun v _ => hc' v)
      _ = (Fintype.card V)^2 := by simp [pow_two]
  omega

end PathPrinting.Forest.CutPlan
