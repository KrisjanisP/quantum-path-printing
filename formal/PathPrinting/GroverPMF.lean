module

public import PathPrinting.GroverStep
public import PathPrinting.GroverWindow
public import PathPrinting.GroverRetries

@[expose] public section
noncomputable section
namespace PathPrinting.Grover
open scoped BigOperators

variable {n : ℕ}

def slot (hn : 0 < n) (mark : Fin n → Bool) (j : ℕ) : PMF (Fin n) := by
  refine PMF.ofFintype (fun i => ENNReal.ofReal ((vector mark j i)^2/n)) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.sum_div,
    vector_norm hn, div_self (by positivity : (n:ℝ) ≠ 0), ENNReal.ofReal_one]

theorem slot_real (hn : 0 < n) (mark : Fin n → Bool) (j : ℕ) (i : Fin n) :
    (slot hn mark j i).toReal = (vector mark j i)^2/n := by
  rw [slot, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity)]

def checked (hn : 0 < n) (mark : Fin n → Bool) (j : ℕ) : PMF (Option (Fin n)) :=
  (slot hn mark j).map fun i => if mark i then some i else none

theorem checked_sound (hn : 0 < n) (mark : Fin n → Bool) (j : ℕ) :
    Sound (checked hn mark j) (fun i => mark i = true) := by
  intro i hi
  obtain ⟨k,_,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
  split at he
  · cases he
    assumption
  · contradiction

theorem checked_none (hn : 0 < n) (mark : Fin n → Bool) (j : ℕ) :
    (checked hn mark j none).toReal = 1 - density mark * (orbit (density mark) j).1^2 := by
  classical
  rw [checked,PMF.map_apply,tsum_fintype,ENNReal.toReal_sum]
  · let a := (orbit (density mark) j).1
    trans ∑ i, ((vector mark j i)^2 - (if mark i then a^2 else 0))/n
    · apply Finset.sum_congr rfl
      intro i _
      by_cases h : mark i = true
      · simp [h,vector_eq hn, a]
      · simp [h,slot_real]
    simp only [← Finset.sum_div, Finset.sum_sub_distrib, vector_norm hn,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, a, density]
    rw [sub_div,div_self (by positivity : (n:ℝ) ≠ 0)]
    ring
  · intro i _
    by_cases h : mark i = true <;> simp [h,PMF.apply_ne_top]

/-- Use the same uniform preparation as a zero-iteration slot draw
to choose the number of iterations, independently of the mark oracle. -/
def randomLength (hn : 0 < n) (mark : Fin n → Bool) : PMF (Option (Fin n)) :=
  (slot (window_pos n) (fun _ => false) 0).bind fun j => checked hn mark j.val

theorem randomLength_sound (hn : 0 < n) (mark : Fin n → Bool) :
    Sound (randomLength hn mark) (fun i => mark i = true) := by
  intro i hi
  obtain ⟨j,_,hj⟩ := (PMF.mem_support_bind_iff _ _ _).mp hi
  exact checked_sound hn mark j i hj

theorem randomLength_none (hn : 0 < n) (mark : Fin n → Bool) :
    (randomLength hn mark none).toReal =
      1 - (∑ j ∈ Finset.range (window n), density mark * (orbit (density mark) j).1^2) /
        window n := by
  rw [randomLength,PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul,slot_real,vector,one_pow,checked_none,← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rw [← Fin.sum_univ_eq_sum_range]
    have hw : (window n:ℝ) ≠ 0 := by exact_mod_cast (window_pos n).ne'
    field_simp
  · intro _ _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

theorem sparse (hn : 0 < n) {mark : Fin n → Bool}
    (h : ∃ i, mark i = true) (hu : density mark ≤ 1/2) :
    (randomLength hn mark none).toReal ≤ 3/4 := by
  have hl := density_one hn h
  have hp : 0 < density mark := by
    by_contra! h
    exact (by linarith [mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg (α := ℝ) n)] : False)
  have hm : 4 ≤ density mark * (window n:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (window_bounds hn).1 hp.le]
  have hw : (0:ℝ) < window n := by exact_mod_cast window_pos n
  rw [randomLength_none]
  have he := (le_div_iff₀ hw).mpr
    (show (1:ℝ)/4 * window n ≤ ∑ j ∈ Finset.range (window n),
      density mark * (orbit (density mark) j).1^2 by linarith [average hp hu hm])
  linarith

end PathPrinting.Grover
