module

public import PathPrinting.BallMajorant
public import PathPrinting.BallLimit

@[expose] public section
noncomputable section
namespace PathPrinting.Balls

/-- Polynomial parameters. The only dependence on the graph size or
the requested failure probability is through logarithms. -/
def size (N A : ℕ) (α δ : ℝ) : Base where
  val := 200000 + (A:ℝ) + |α⁻¹| + Nat.clog 2 (N+1) + |Real.log δ|
  large := by
    linarith [Nat.cast_nonneg (α := ℝ) A, abs_nonneg α⁻¹,
      Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (N+1)), abs_nonneg (Real.log δ)]

variable {X : Base} {α δ x y z : ℝ} {a b N A : ℕ}

theorem size_inputs (N A : ℕ) (ha : 0 < α) (hd : 0 < δ) (hd' : δ ≤ 1) :
    let X := size N A α δ
    X.Cost A 1 ∧ X.Cost α⁻¹ 1 ∧ X.Cost (Nat.clog 2 (N+1)) 1 ∧
      X.Cost (-Real.log δ) 1 := by
  have hl := Real.log_nonpos hd.le hd'
  have hn := Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (N+1))
  have hA := Nat.cast_nonneg (α := ℝ) A
  have hi := inv_nonneg.mpr ha.le
  refine ⟨⟨hA,?_⟩,⟨hi,?_⟩,⟨hn,?_⟩,⟨neg_nonneg.mpr hl,?_⟩⟩ <;>
    simp only [size,pow_one,abs_of_nonneg hi,abs_of_nonpos hl] <;> linarith

namespace Base

theorem Cost.log (hx : X.Cost x a) (h : 1 ≤ x) : X.Cost (Real.log x) a :=
  hx.mono (Real.log_nonneg h) ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))

theorem log_size (hn : X.Cost (Nat.clog 2 (N+1)) 1) : X.Cost (Real.log ((N:ℝ)+1)) 1 := by
  have hp : (N:ℝ)+1 ≤ (2:ℝ)^Nat.clog 2 (N+1) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (N+1)
  have he := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at he
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact hn.mono (Real.log_nonneg (by simp))
    (he.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hl))

theorem Cost.split_risk (hx : X.Cost (-Real.log x) a) (hy : X.Cost (Real.log y) b)
    (h : 0 < x) (h' : 0 < y) : X.Cost (-Real.log (x/y)) (max a b+1) := by
  rw [Real.log_div h.ne' h'.ne',neg_sub,sub_eq_neg_add]
  exact hx.add hy

/-- Keep `N` inside a logarithm when applying a union bound. -/
theorem Cost.log_fanout (hx : X.Cost x a) (hn : X.Cost (Real.log ((N:ℝ)+1)) 1) :
    X.Cost (Real.log (1+x*N)) (a+2) := by
  have h := hx.nonneg
  have h1 : 1 ≤ 1+x*N := le_add_of_nonneg_right (by positivity)
  have h2 : 1+x*N ≤ (1+x)*(N+1:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hl := Real.log_le_log (by linarith : 0 < 1+x*N) h2
  rw [Real.log_mul (by positivity) (by positivity)] at hl
  have hh := ((X.unit.add hx).log (by linarith)).add hn
  exact (hh.raise (by omega : max (max 0 a + 1) 1 + 1 ≤ a+2)).mono
    (Real.log_nonneg h1) hl

theorem Cost.repeats (hx : X.Cost (-Real.log x) a) (hy : X.Cost y⁻¹ b) :
    X.Cost (Confidence.repeats y x) (a+b+1) := by
  rw [Confidence.repeats,div_eq_mul_inv]
  exact (hx.mul hy).ceil

theorem maxDepth_bound (hA : X.Cost A 1) (ha : X.Cost α⁻¹ 1)
    (hn : X.Cost (Real.log ((N:ℝ)+1)) 1) :
    X.Cost (maxDepth A α N) 20 := by
  have hl : X.Cost (-Real.log (1/((N:ℝ)+1))) 1 := by simpa [one_div] using hn
  have hc : X.Cost (4096:ℝ) 1 := X.const (by norm_num) (by norm_num)
  have hd : X.Cost (20000:ℝ) 1 := X.const (by norm_num) (by norm_num)
  have he : X.Cost (2:ℝ) 1 := X.const (by norm_num) (by norm_num)
  have hi : X.Cost (α^4/(4096*20000^2*(A:ℝ)^6)/2)⁻¹ 18 := by
    rw [inv_div,div_eq_mul_inv,inv_div,div_eq_mul_inv,← inv_pow]
    exact (he.mul (((hc.mul (hd.pow 2)).mul (hA.pow 6)).mul (ha.pow 4))).raise (by decide)
  exact hl.repeats hi

theorem nodeBudget_bound (hd : 0 < δ) (hl : X.Cost (-Real.log δ) 1)
    (hm : X.Cost (maxDepth A α N) 20) (hn : X.Cost (Real.log ((N:ℝ)+1)) 1) :
    X.Cost (-Real.log (nodeBudget A α N (δ/2))) 24 := by
  have h2 : X.Cost (2:ℝ) 1 := X.const (by norm_num) (by norm_num)
  have h := hl.split_risk (h2.log (by norm_num)) hd (by norm_num)
  rw [nodeBudget,← mul_assoc]
  exact h.split_risk ((hm.mul h2).log_fanout hn) (by positivity) (by positivity)

end Base
end PathPrinting.Balls
