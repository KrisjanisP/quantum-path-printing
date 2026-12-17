module

public import PathPrinting.BallVoltage
public import PathPrinting.GraphFlow
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

@[expose] public section
noncomputable section
namespace PathPrinting.GraphFlow
open scoped BigOperators
open SimpleGraph

variable {V : Type*} [Fintype V]
local instance : DecidableEq V := Classical.decEq V
local instance deletionEdgeDecEq (G : SimpleGraph V) : DecidableEq G.edgeSet := Classical.decEq _

/-- A resistance lower bound represented by a unit voltage, including disconnects. -/
def ResistanceGE (G : SimpleGraph V) (x y : V) (L : ℝ) : Prop :=
  ∃ u : V → ℝ, u x - u y = 1 ∧ L * PathEnergy.energy G u ≤ 1

private lemma delete_energy (G : SimpleGraph V) (N : Flow.Net V G.edgeSet)
    (hN : IsOrientation G N) (S : Finset G.edgeSet) (u : V → ℝ) :
    PathEnergy.energy (G.deleteEdges (Subtype.val '' (↑S : Set G.edgeSet))) u =
      ∑ i ∈ Sᶜ, (Flow.grad N u i)^2 := by
  classical
  have hem (a : Sym2 V) :
      a ∈ (G.deleteEdges (Subtype.val '' (↑S : Set G.edgeSet))).edgeFinset ↔
        a ∈ G.edgeSet ∧ a ∉ Subtype.val '' (↑S : Set G.edgeSet) := by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges]
    rfl
  unfold PathEnergy.energy
  apply Finset.sum_bij (fun a ha => (⟨a, (by
    have h := (hem a).mp (by
      convert ha using 1; congr 2; exact Subsingleton.elim _ _)
    exact h.1)⟩ : G.edgeSet))
  · intro a ha
    have h := (hem a).mp (by
      convert ha using 1; congr 2; exact Subsingleton.elim _ _)
    simp only [Finset.mem_compl]
    intro hs
    exact h.2 ⟨⟨a, h.1⟩, hs, rfl⟩
  · intro a ha b hb hab
    exact congrArg Subtype.val hab
  · intro i hi
    refine ⟨i.val, ?_, rfl⟩
    have hmem := (hem i.val).mpr (by
      simp only [Set.mem_image]
      refine ⟨i.property, ?_⟩
      rintro ⟨j, hj, hjv⟩
      have : j = i := Subtype.ext hjv
      subst j
      exact (Finset.mem_compl.mp hi) hj)
    convert hmem using 1; congr 2; exact Subsingleton.elim _ _
  · intro a ha
    have hm : a ∈ G.edgeSet := ((hem a).mp (by
      convert ha using 1; congr 2; exact Subsingleton.elim _ _)).1
    have hh := hN (⟨a, hm⟩ : G.edgeSet)
    change s(N.tail ⟨a, hm⟩, N.head ⟨a, hm⟩) = a at hh
    conv_lhs => rw [← hh]
    simp [Flow.grad]

theorem resistanceGE_delete_finset_iff (G : SimpleGraph V) (N : Flow.Net V G.edgeSet)
    (hN : IsOrientation G N) {x y : V} (hxy : x ≠ y) {L : ℝ} (hL : 0 < L)
    (S : Finset G.edgeSet) :
    ResistanceGE (G.deleteEdges (Subtype.val '' (↑S : Set G.edgeSet))) x y L ↔
      ∀ z, Flow.UnitFlow N x y z → (∀ e ∈ S, z e = 0) → L ≤ Flow.energy z := by
  classical
  constructor
  · rintro ⟨u, hu, hbound⟩ z hz he
    rw [delete_energy G N hN S u] at hbound
    have hsum : (∑ i ∈ Sᶜ, z i * Flow.grad N u i) = 1 := by
      have hh := Finset.sum_add_sum_compl S (fun i => z i * Flow.grad N u i)
      have hzero : (∑ i ∈ S, z i * Flow.grad N u i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp [he i hi]
      rw [hzero, zero_add, hz u, hu] at hh
      exact hh
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Sᶜ z (Flow.grad N u)
    rw [hsum] at hc
    have hp : (∑ i ∈ Sᶜ, (z i)^2) ≤ Flow.energy z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => sq_nonneg (z i))
    have hnon := Finset.sum_nonneg (s := Sᶜ)
      (fun i _ => sq_nonneg (Flow.grad N u i))
    have hprod := mul_le_mul_of_nonneg_right hp hnon
    nlinarith [mul_nonneg (sub_nonneg.mpr hbound) (Flow.energy_nonneg z)]
  · intro hlower
    obtain ⟨u, hu, _, hcost⟩ := Flow.deletion_voltage hxy S hL hlower
    refine ⟨u, hu, ?_⟩
    rw [delete_energy G N hN S u]
    have hcost' : (∑ i ∈ Sᶜ, (Flow.grad N u i)^2) ≤ 1 / L := by
      convert hcost using 1
    have := (le_div_iff₀ hL).mp hcost'
    nlinarith

theorem resistanceGE_delete_iff (G : SimpleGraph V) (N : Flow.Net V G.edgeSet)
    (hN : IsOrientation G N) {x y : V} (hxy : x ≠ y) {L : ℝ} (hL : 0 < L)
    (e : G.edgeSet) :
    ResistanceGE (G.deleteEdges {e.val}) x y L ↔
      ∀ z, Flow.UnitFlow N x y z → z e = 0 → L ≤ Flow.energy z := by
  classical
  simpa using resistanceGE_delete_finset_iff G N hN hxy hL {e}

theorem resistanceGE_iff (G : SimpleGraph V) (N : Flow.Net V G.edgeSet)
    (hN : IsOrientation G N) {x y : V} (hxy : x ≠ y) {L : ℝ} (hL : 0 < L) :
    ResistanceGE G x y L ↔ ∀ z, Flow.UnitFlow N x y z → L ≤ Flow.energy z := by
  classical
  constructor
  · rintro ⟨u, hu, hbound⟩ z hz
    rw [← grad_energy G N hN u] at hbound
    have hc := Flow.voltage_cauchy hz u
    rw [hu] at hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hbound) (Flow.energy_nonneg z)]
  · intro hlower
    obtain ⟨u, hu, _, hcost⟩ := Flow.deletion_voltage hxy (∅ : Finset G.edgeSet) hL
      (by intro z hz _; exact hlower z hz)
    refine ⟨u, hu, ?_⟩
    rw [← grad_energy G N hN u]
    have hcost' : Flow.energy (Flow.grad N u) ≤ 1 / L := by
      simpa [Flow.energy] using hcost
    have := (le_div_iff₀ hL).mp hcost'
    nlinarith

end PathPrinting.GraphFlow
