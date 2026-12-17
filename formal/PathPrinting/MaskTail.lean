module

public import PathPrinting.MaskLaw
public import PathPrinting.ChanceProd

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin
open SeedWalk Finset
variable {Ω I : Type} [Fintype Ω] [Nonempty Ω] {X : Ω → I → ℝ}
    {E p D A N : ℝ} {k : ℕ}

theorem moment_tail (f : Ω → ℝ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    chance {ω | t < |f ω|} * (Fintype.card Ω : ℝ) * t^(2*k) ≤ ∑ ω, f ω^(2*k) := by
  classical
  have ho : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  rw [chance_avg,avg,div_mul_cancel₀ _ ho,sum_mul]
  apply sum_le_sum
  intro ω _
  rw [← (even_two_mul k).pow_abs (f ω)]
  simp only [Set.mem_ofPred_eq]
  split
  · rename_i h
    rw [one_mul]
    exact pow_le_pow_left₀ ht.le h.le _
  · rw [zero_mul]; positivity

/-- Local deviation, uniform in the size of the set. D controls the
relative tolerance. N controls the exceptional tuples term N^(-k). -/
theorem Moments.tail (h : Moments X p E) (s : Finset I)
    (hd : 0 < D) (ha : 0 < A) (hn : 0 < N) (hk : D*(k:ℝ)^2*N ≤ A) :
    chance {ω | A+s.card/D < |(∑ i ∈ s, X ω i) - (s.card:ℝ)*p|} ≤
      1/N^k + (2*D)^(2*k)*E/(Fintype.card Ω:ℝ) := by
  let t := A+s.card/D
  have ht : 0 < t := by unfold t; positivity
  have hc : (s.card:ℝ) ≤ D*t := by
    unfold t
    rw [mul_add,mul_div_cancel₀ _ hd.ne']
    exact le_add_of_nonneg_left (by positivity)
  have h₁ : (s.card:ℝ)^k * (k:ℝ)^(2*k) ≤ 1/N^k * t^(2*k) := by
    have hs : (s.card:ℝ) * (k:ℝ)^2 * N ≤ t^2 := by
      calc
        _ ≤ D*t*(k:ℝ)^2*N := by gcongr
        _ = t*(D*(k:ℝ)^2*N) := by ring
        _ ≤ t*t := mul_le_mul_of_nonneg_left (hk.trans
          (le_add_of_nonneg_right (by positivity))) ht.le
        _ = _ := (sq t).symm
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
    rw [pow_mul,pow_mul,← mul_pow,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hs k
  have h₂ : (2*(s.card:ℝ))^(2*k)*E ≤ (2*D)^(2*k)*E*t^(2*k) := by
    rw [mul_right_comm _ E,← mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hc (by norm_num)) _) h.pos
  have ho : 0 < (Fintype.card Ω:ℝ) := by positivity
  apply le_of_mul_le_mul_right _ ho
  apply le_of_mul_le_mul_right _ (pow_pos ht (2*k))
  apply (moment_tail (fun ω => (∑ i ∈ s, X ω i) - (s.card:ℝ)*p) ht k).trans
  apply (h.interval s k).trans
  rw [add_mul,div_mul_cancel₀ _ ho.ne',add_mul,mul_right_comm (1/N^k)]
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ ho.le) h₂

def hits (b : Ω → I → Bool) (ω : Ω) (s : Finset I) := s.filter (b ω ·)

omit [Fintype Ω] [Nonempty Ω] in
theorem hit_count (b : Ω → I → Bool) (ω : Ω) (s : Finset I) :
    (∑ i ∈ s, flag b ω i) = ((hits b ω s).card:ℝ) := by
  simp only [flag,hits,sum_boole]

theorem Moments.count {b : Ω → I → Bool} (h : Moments (flag b) p E) (s : Finset I)
    (hd : 0 < D) (ha : 0 < A) (hn : 0 < N) (hk : D*(k:ℝ)^2*N ≤ A) :
    chance {ω | ¬ |((hits b ω s).card:ℝ) - s.card*p| ≤ A+s.card/D} ≤
      1/N^k + (2*D)^(2*k)*E/(Fintype.card Ω:ℝ) := by
  simpa only [hit_count,not_le] using h.tail s hd ha hn hk

end PathPrinting.Blocks.Thin
