module

public import PathPrinting.Chance
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace PathPrinting.SeedWalk

open scoped BigOperators

variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

lemma chance_avg {C : Type} [Fintype C] [Nonempty C] (X : Set C) :
    chance X = avg (fun c => by classical exact if c ∈ X then 1 else 0) := by
  let _ : MeasurableSpace C := ⊤
  have : MeasurableSingletonClass C := ⟨fun _ => trivial⟩
  exact uniform_avg X

lemma chance_fibers (X : Set (A × B)) :
    chance X = avg (fun a => chance {b | (a,b) ∈ X}) := by
  classical
  rw [chance_avg, avg_prod]
  congr 1
  funext a
  rw [chance_avg]
  rfl

theorem chance_pair (S E : Set A) (F : A → Set B) (p q : ℝ)
    (hs : 0 < chance S) (he : chance (S ∩ E) / chance S ≤ p)
    (hf : ∀ a, chance (F a) ≤ q) :
    chance {w : A × B | w.1 ∈ S} = chance S ∧
    chance {w : A × B | w.1 ∈ S ∧ (w.1 ∈ E ∨ w.2 ∈ F w.1)} / chance S ≤ p + q := by
  classical
  have hq : 0 ≤ q := by
    obtain ⟨a⟩ := ‹Nonempty A›
    have hnon : 0 ≤ chance (F a) := by rw [chance_eq]; positivity
    exact hnon.trans (hf a)
  have hfirst : chance {w : A × B | w.1 ∈ S} = chance S := by
    rw [chance_fibers, chance_avg]
    congr 1
    funext a
    by_cases ha : a ∈ S <;> simp [ha, chance_avg, avg_const]
  refine ⟨hfirst, ?_⟩
  let g : A → ℝ := fun a => if a ∈ S ∩ E then 1 else 0
  let h : A → ℝ := fun a => if a ∈ S then 1 else 0
  have hbound : chance {w : A × B | w.1 ∈ S ∧ (w.1 ∈ E ∨ w.2 ∈ F w.1)} ≤
      avg (fun a => g a + h a * q) := by
    rw [chance_fibers]
    unfold avg
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : a ∈ S <;> by_cases hb : a ∈ E
    · simp [ha, hb, g, h, chance_avg, avg_const, hq]
    · simpa [ha, hb, g, h] using hf a
    · simp [ha, g, h, chance_avg, avg_const]
    · simp [ha, g, h, chance_avg, avg_const]
  have hsum : avg (fun a => g a + h a * q) = chance (S ∩ E) + chance S * q := by
    have hg : avg g = chance (S ∩ E) := by simpa [g] using (chance_avg (S ∩ E)).symm
    have hh : avg h = chance S := by simpa [h] using (chance_avg S).symm
    rw [← hg, ← hh]
    unfold avg
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, add_div]
    ring
  rw [hsum] at hbound
  have hep : chance (S ∩ E) ≤ p * chance S := (div_le_iff₀ hs).mp he
  apply (div_le_iff₀ hs).mpr
  nlinarith

end PathPrinting.SeedWalk
