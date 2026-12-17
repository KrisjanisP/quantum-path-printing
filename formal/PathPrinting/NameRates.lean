module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace PathPrinting.Electrical.Beam

theorem quote_poly (N d D n : ℕ) (W : ℝ)
    (hN : 1 ≤ N) (hd : 1 ≤ d) (hD : 1 ≤ D) (hn : 1 ≤ n)
    (hw : W ≤ 2*(D:ℝ)*n) :
    let Y := 8*(N:ℝ)^820 * Real.sqrt (2*(D:ℝ)*n*d)
    let T := 1+(N:ℝ)^800*2*Real.sqrt ((d:ℝ)*W)
    1 ≤ Y ∧ (((N:ℝ)^20+1)*T ≤ Y) ∧ (((N:ℝ)^20+1)*(⌈T⌉₊:ℝ) ≤ Y) := by
  intro Y T
  let X := Real.sqrt (2*(D:ℝ)*n*d)
  let A := (N:ℝ)^800
  let B := (N:ℝ)^20
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hdr : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hDr : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hX : 1 ≤ X := by
    change 1 ≤ Real.sqrt _
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hDr) hnr) hdr)
  have hA : 1 ≤ A := one_le_pow₀ hNr
  have hB : 1 ≤ B := one_le_pow₀ hNr
  have hAX : 1 ≤ A*X := one_le_mul_of_one_le_of_one_le hA hX
  have hs : Real.sqrt ((d:ℝ)*W) ≤ X := Real.sqrt_le_sqrt (calc
    (d:ℝ)*W ≤ (d:ℝ)*(2*(D:ℝ)*n) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := mul_comm _ _)
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hTcap : T+1 ≤ 4*A*X := by
    change 1 + A*2*Real.sqrt ((d:ℝ)*W) + 1 ≤ _
    have htwo : 2 ≤ 2*(A*X) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hAX (show (0:ℝ) ≤ 2 by norm_num)
    calc
      _ = 2 + A*2*Real.sqrt ((d:ℝ)*W) := by ring
      _ ≤ 2 + A*2*X := add_le_add (le_refl 2) (mul_le_mul_of_nonneg_left hs (by positivity))
      _ ≤ 2*(A*X) + A*2*X := add_le_add htwo le_rfl
      _ = _ := by ring
  have hBcap : B+1 ≤ 2*B := by
    simpa only [two_mul] using add_le_add (le_refl B) hB
  have hproduct (z : ℝ) (hz : z ≤ 4*A*X) : (B+1)*z ≤ Y := calc
    _ ≤ (B+1)*(4*A*X) := mul_le_mul_of_nonneg_left hz (by positivity)
    _ ≤ (2*B)*(4*A*X) := mul_le_mul_of_nonneg_right hBcap (by positivity)
    _ = 8*(B*A)*X := by ring
    _ = Y := by
      change 8*((N:ℝ)^20*(N:ℝ)^800)*X = 8*(N:ℝ)^820*X
      rw [← pow_add]
  refine ⟨?_, hproduct _ ?_, hproduct _ ?_⟩
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hNr)) hX
  · exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans hTcap
  · exact (Nat.ceil_lt_add_one hT).le.trans hTcap

theorem list_root (D n d : ℕ) :
    Real.sqrt (2*(D:ℝ)*n*d) = Real.sqrt (2*(D:ℝ)) * Real.sqrt ((n:ℝ)*d) := by
  rw [mul_assoc (2*(D:ℝ)), Real.sqrt_mul (by positivity : 0 ≤ 2*(D:ℝ))]

theorem matrix_root (n d : ℕ) :
    Real.sqrt (2*(n:ℝ)*n*d) = Real.sqrt 2 * n * Real.sqrt d := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  rw [mul_assoc (2:ℝ) (n:ℝ) (n:ℝ),
    Real.sqrt_mul (by positivity : 0 ≤ 2*((n:ℝ)*n)),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_mul hn, Real.mul_self_sqrt hn]

end PathPrinting.Electrical.Beam
