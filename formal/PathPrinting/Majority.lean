module

public import PathPrinting.Draws
public import Mathlib.Data.Finset.Powerset

@[expose] public section
noncomputable section

namespace PathPrinting.BadWalk

open MeasureTheory
open scoped BigOperators

theorem majority {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {L : ℕ} (bad : Ω → Finset (Fin L))
    (q : ℝ) (hq : 0 ≤ q)
    (h : ∀ s : Finset (Fin L), s.card = (L+1)/2 →
      μ.real {ω | s ⊆ bad ω} ≤ q) :
    μ.real {ω | L ≤ 2*(bad ω).card} ≤ (2:ℝ)^L * q := by
  classical
  let E : Finset (Fin L) → Set Ω := fun s =>
    if s.card = (L+1)/2 then {ω | s ⊆ bad ω} else ∅
  have hcover : {ω | L ≤ 2*(bad ω).card} ⊆ ⋃ s, E s := by
    intro ω hω
    change L ≤ 2*(bad ω).card at hω
    have hc : (L+1)/2 ≤ (bad ω).card := by omega
    obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hc
    exact Set.mem_iUnion.mpr ⟨s, by simp [E, hcard, hs]⟩
  have hE : ∀ s, μ.real (E s) ≤ q := by
    intro s
    by_cases hs : s.card = (L+1)/2
    · simpa [E, hs] using h s hs
    · simpa [E, hs] using hq
  calc
    _ ≤ μ.real (⋃ s, E s) := measureReal_mono hcover
    _ ≤ ∑ s, μ.real (E s) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _s : Finset (Fin L), q := Finset.sum_le_sum (fun s _ => hE s)
    _ = _ := by simp [Fintype.card_finset]

theorem all_majorities {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L : ℕ}
    (bad : A → Ω → Finset (Fin L)) (q : ℝ) (hq : 0 ≤ q)
    (h : ∀ (a : A) (s : Finset (Fin L)), s.card = (L+1)/2 →
      μ.real {ω | s ⊆ bad a ω} ≤ q) :
    μ.real {ω | ∃ a, L ≤ 2*(bad a ω).card} ≤
      Fintype.card A * ((2:ℝ)^L*q) := by
  classical
  have heq : {ω | ∃ a, L ≤ 2*(bad a ω).card} =
      ⋃ a, {ω | L ≤ 2*(bad a ω).card} := by ext ω; simp
  rw [heq]
  calc
    _ ≤ ∑ a, μ.real {ω | L ≤ 2*(bad a ω).card} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _a : A, (2:ℝ)^L*q :=
      Finset.sum_le_sum (fun a _ => majority μ (bad a) q hq (h a))
    _ = _ := by simp

end PathPrinting.BadWalk
