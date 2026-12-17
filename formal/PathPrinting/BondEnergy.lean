module

public import PathPrinting.Promise
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section
namespace PathPrinting.Blocks

open SimpleGraph GraphFlow Flow
open scoped BigOperators

variable {V : Type*}

def Cross (U : Set V) : Sym2 V → Prop :=
  Sym2.lift ⟨fun x y => ¬ (x ∈ U ↔ y ∈ U), fun _ _ => propext (not_congr iff_comm)⟩

@[simp] theorem cross_mk (U : Set V) (x y : V) :
    Cross U s(x,y) ↔ ¬ (x ∈ U ↔ y ∈ U) := Iff.rfl

def boundary (G : SimpleGraph V) (U : Set V) : Set (Sym2 V) :=
  {e | e ∈ G.edgeSet ∧ Cross U e}

variable [Fintype V] {G : SimpleGraph V} {a b : V} {d B : ℕ}

/-- Pairwise edge-disjoint cuts separating the terminals bound the energy of a unit flow. -/
theorem bond_energy (N : Net V G.edgeSet) (hN : IsOrientation G N)
    {f : G.edgeSet → ℝ} (hf : UnitFlow N a b f) (U : Fin d → Set V)
    (ha : ∀ i, a ∉ U i) (hb : ∀ i, b ∈ U i)
    (hc : ∀ i, (boundary G (U i)).ncard ≤ B)
    (hd : Pairwise fun i j => Disjoint (boundary G (U i)) (boundary G (U j))) :
    (d : ℝ) ≤ B * energy f := by
  classical
  let S (i : Fin d) : Finset G.edgeSet :=
    Finset.univ.filter fun e => e.val ∈ boundary G (U i)
  have hmem (i : Fin d) (e : G.edgeSet) :
      e ∈ S i ↔ e.val ∈ boundary G (U i) := by
    simp [S]
  have hcross (i : Fin d) (e : G.edgeSet) :
      e ∈ S i ↔ ¬ (N.tail e ∈ U i ↔ N.head e ∈ U i) := by
    rw [hmem]
    change (e.val ∈ G.edgeSet ∧ Cross (U i) e.val) ↔ _
    rw [and_iff_right e.property, ← hN e, cross_mk]
  have hcard (i : Fin d) : (S i).card ≤ B := by
    let hbfin : (boundary G (U i)).Finite := Set.toFinite _
    have hbi := hc i
    rw [Set.ncard_eq_toFinset_card _ hbfin] at hbi
    exact (Finset.card_le_card_of_injOn Subtype.val
      (fun e he => hbfin.mem_toFinset.mpr ((hmem i e).mp he))
      (fun _ _ _ _ he => Subtype.ext he)).trans hbi
  have hsingle (i : Fin d) : (1 : ℝ) ≤ (B : ℝ) * ∑ e ∈ S i, (f e)^2 := by
    let p : V → ℝ := fun v => if v ∈ U i then 0 else 1
    let q : G.edgeSet → ℝ := fun e => f e * grad N p e
    have hq : (∑ e ∈ S i, q e) = 1 := by
      calc
        _ = ∑ e, q e := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro e _ he
          have hn := mt (hcross i e).mpr he
          by_cases ht : N.tail e ∈ U i <;> by_cases hh : N.head e ∈ U i <;>
            simp [q, grad, p, ht, hh] at hn ⊢
        _ = 1 := by simpa [q, p, ha i, hb i] using hf p
    have hsq (e : G.edgeSet) (he : e ∈ S i) : (q e)^2 = (f e)^2 := by
      have hn := (hcross i e).mp he
      by_cases ht : N.tail e ∈ U i <;> by_cases hh : N.head e ∈ U i <;>
        simp [q, grad, p, ht, hh] at hn ⊢
    have hcs := sq_sum_le_card_mul_sum_sq (s := S i) (f := q)
    rw [hq, one_pow, Finset.sum_congr rfl hsq] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard i)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hdis : (↑(Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint S := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun {e} hei hej =>
      Set.disjoint_left.mp (hd hij) ((hmem i e).mp hei) ((hmem j e).mp hej)
  calc
    (d : ℝ) = ∑ _i : Fin d, (1 : ℝ) := by simp
    _ ≤ ∑ i : Fin d, (B : ℝ) * ∑ e ∈ S i, (f e)^2 :=
      Finset.sum_le_sum fun i _ => hsingle i
    _ = (B : ℝ) * ∑ e ∈ Finset.univ.biUnion S, (f e)^2 := by
      rw [Finset.sum_biUnion hdis]
      simp_rw [Finset.mul_sum]
    _ ≤ (B : ℝ) * energy f :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)
        (Nat.cast_nonneg B)

end PathPrinting.Blocks
