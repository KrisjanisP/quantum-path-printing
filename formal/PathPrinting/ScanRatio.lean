module

public import PathPrinting.EdgeRegion

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

def divisor (n h : ℕ) := max n (2*h)
def gapCount (n h : ℕ) := 2*n - divisor n h

theorem divisor_le (n h : ℕ) (hh : h ≤ n) : divisor n h ≤ 2*n := by
  simp only [divisor, max_le_iff]
  omega

theorem divisor_pos (n h : ℕ) (hn : 0 < n) : 0 < divisor n h :=
  lt_of_lt_of_le hn (le_max_left _ _)

theorem clamp_eq (n h : ℕ) (hn : 0 < n) (hh : h ≤ n) :
    min 1 (max (1/2 : ℝ) (h / (n:ℝ))) =
      divisor n h / (2*(n:ℝ)) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hhR : (h:ℝ) ≤ n := by exact_mod_cast hh
  have hdiv : (h:ℝ) / n ≤ 1 := (div_le_one hnR).2 hhR
  rw [min_eq_right (max_le (by norm_num) hdiv)]
  by_cases hc : n ≤ 2*h
  · have hcR : (n:ℝ) ≤ 2*h := by exact_mod_cast hc
    rw [max_eq_right (by apply (le_div_iff₀ hnR).2; linarith),
      divisor, max_eq_right hc]
    push_cast
    field_simp
  · have hc' : 2*h ≤ n := by omega
    have hcR : (2:ℝ)*h ≤ n := by exact_mod_cast hc'
    rw [max_eq_left (by apply (div_le_iff₀ hnR).2; linarith),
      divisor, max_eq_left (by omega)]
    field_simp

omit [Fintype V]

theorem lengthValue_eq_ratio (n h : ℕ) (hn : 0 < n) (hh : h ≤ n)
    (j : Q.Scale) :
    Q.lengthValue j (h / (n:ℝ)) =
      4*2^j.val * (gapCount n h / (divisor n h : ℝ)) := by
  have hd : (0:ℝ) < divisor n h := by exact_mod_cast divisor_pos n h hn
  have hle := divisor_le n h hh
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hgap : (gapCount n h : ℝ) = 2*(n:ℝ) - divisor n h := by
    simp [gapCount, Nat.cast_sub hle]
  rw [lengthValue, clamp_eq n h hn hh, hgap]
  field_simp

theorem lengthValue_compare (n h b : ℕ) (hn : 0 < n) (hh : h ≤ n) (hb : b ≤ n)
    (j : Q.Scale) :
    5 * Q.lengthValue j (h/(n:ℝ)) ≤ 4 * Q.lengthValue j (b/(n:ℝ)) ↔
      5 * gapCount n h * divisor n b ≤ 4 * gapCount n b * divisor n h := by
  rw [Q.lengthValue_eq_ratio n h hn hh, Q.lengthValue_eq_ratio n b hn hb]
  have dh : (0:ℝ) < divisor n h := by exact_mod_cast divisor_pos n h hn
  have db : (0:ℝ) < divisor n b := by exact_mod_cast divisor_pos n b hn
  have hp : (0:ℝ) < 4 * 2^j.val := by positivity
  have hc : (5 * gapCount n h * divisor n b : ℝ) ≤
      (4 * gapCount n b * divisor n h : ℝ) ↔
      5 * gapCount n h * divisor n b ≤ 4 * gapCount n b * divisor n h := by
    exact_mod_cast Iff.rfl
  rw [← hc]
  have hcancel : (5 * (4 * 2^j.val * (gapCount n h / (divisor n h : ℝ))) ≤
      4 * (4 * 2^j.val * (gapCount n b / (divisor n b : ℝ)))) ↔
      5 * (gapCount n h : ℝ) / divisor n h ≤
        4 * (gapCount n b : ℝ) / divisor n b := by
    have := mul_le_mul_iff_left₀ (a := 4 * 2^j.val)
      (b := 5 * (gapCount n h : ℝ) / divisor n h)
      (c := 4 * (gapCount n b : ℝ) / divisor n b) hp
    simpa only [mul_div_assoc, mul_assoc, mul_comm, mul_left_comm] using this
  rw [hcancel, div_le_div_iff₀ dh db]

theorem product_bound (n h b : ℕ) (hb : b ≤ n) :
    5 * gapCount n h * divisor n b ≤ 20*n^2 ∧
    4 * gapCount n h * divisor n b ≤ 20*n^2 := by
  have hg : gapCount n h ≤ 2*n := Nat.sub_le _ _
  have hd := divisor_le n b hb
  have hm := Nat.mul_le_mul hg hd
  constructor <;> nlinarith

theorem eighth_lt_iff (n h : ℕ) (hn : 0 < n) :
    (1/8 : ℝ) < h/(n:ℝ) ↔ n < 8*h := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hnR]
  constructor
  · intro H
    have : (n:ℝ) < 8*h := by linarith
    exact_mod_cast this
  · intro H
    have : (n:ℝ) < 8*h := by exact_mod_cast H
    linarith

theorem le_one128_iff (n h : ℕ) (hn : 0 < n) :
    (h:ℝ)/(n:ℝ) ≤ 1/128 ↔ 128*h ≤ n := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hnR]
  constructor
  · intro H
    have : (128:ℝ)*h ≤ n := by linarith
    exact_mod_cast this
  · intro H
    have : (128:ℝ)*h ≤ n := by exact_mod_cast H
    linarith

theorem half_le_iff (n h : ℕ) (hn : 0 < n) :
    (1/2:ℝ) ≤ h/(n:ℝ) ↔ n ≤ 2*h := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hnR]
  constructor
  · intro H
    have : (n:ℝ) ≤ 2*h := by linarith
    exact_mod_cast this
  · intro H
    have : (n:ℝ) ≤ 2*h := by exact_mod_cast H
    linarith

end PathPrinting.Forest.Search
