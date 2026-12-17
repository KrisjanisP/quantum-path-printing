module

public import PathPrinting.GroverAverage
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section
namespace PathPrinting.Grover
open scoped BigOperators

variable {n : ℕ}

def phase (mark : Fin n → Bool) (x : Fin n → ℝ) (i : Fin n) :=
  if mark i then -x i else x i

def diffuse (x : Fin n → ℝ) (i : Fin n) :=
  2 * ((∑ k, x k) / (n:ℝ)) - x i

/-- Real amplitudes in units of `1 / sqrt n`. No count of marked
slots occurs in the recurrence, even for an empty marked set. -/
def vector (mark : Fin n → Bool) : ℕ → Fin n → ℝ
  | 0 => fun _ => 1
  | j+1 => diffuse (phase mark (vector mark j))

theorem step_norm (hn : 0 < n) (mark : Fin n → Bool) (x : Fin n → ℝ) :
    ∑ i, (diffuse (phase mark x) i)^2 = ∑ i, x i ^ 2 := by
  let y := phase mark x
  let m := (∑ i, y i) / (n:ℝ)
  have h : (n:ℝ) * m = ∑ i, y i := mul_div_cancel₀ _ (by positivity)
  have hs (i : Fin n) : (diffuse y i)^2 = 4*m^2 - 4*m*y i + x i ^ 2 := by
    have he : y i ^ 2 = x i ^ 2 := by simp only [y,phase]; split <;> ring
    change (2*m-y i)^2 = _
    rw [← he]
    ring
  change ∑ i, (diffuse y i)^2 = _
  simp only [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [← h]
  ring

theorem vector_norm (hn : 0 < n) (mark : Fin n → Bool) (j : ℕ) :
    ∑ i, (vector mark j i)^2 = (n:ℝ) := by
  induction j with
  | zero => simp [vector]
  | succ j ih => rw [vector,step_norm hn,ih]

def density (mark : Fin n → Bool) :=
  ((Finset.univ.filter (fun i => mark i = true)).card:ℝ)/n

theorem density_one (hn : 0 < n) {mark : Fin n → Bool} (h : ∃ i, mark i = true) :
    1 ≤ density mark * n := by
  obtain ⟨i,hi⟩ := h
  unfold density
  rw [div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  exact_mod_cast Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩

private theorem mean_pair (hn : 0 < n) (mark : Fin n → Bool) (a b : ℝ) :
    (∑ i, if mark i then a else b)/(n:ℝ) = density mark * a + (1-density mark)*b := by
  have hs (i : Fin n) : (if mark i then a else b) =
      (if mark i then a-b else 0)+b := by split <;> ring
  simp only [hs, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, density]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The two-dimensional reduction is a consequence of the full slot
iteration. In particular it does not prescribe a rotation from `p`. -/
theorem vector_eq (hn : 0 < n) (mark : Fin n → Bool) (j : ℕ) (i : Fin n) :
    vector mark j i =
      if mark i then (orbit (density mark) j).1 else (orbit (density mark) j).2 := by
  induction j generalizing i with
  | zero => simp [vector,orbit]
  | succ j ih =>
    let a := (orbit (density mark) j).1
    let b := (orbit (density mark) j).2
    have hp (k : Fin n) : phase mark (vector mark j) k = if mark k then -a else b := by
      rw [phase,ih]
      split <;> rfl
    simp only [vector, diffuse, hp, mean_pair hn, orbit, turn, a, b]
    split <;> ring

end PathPrinting.Grover
