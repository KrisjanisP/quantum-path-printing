module

public import PathPrinting.OuterSplit

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Locality Balls

def levels (w b : ℕ) := 4*(w+1)*(b+1)

theorem levels_enough {d b : ℕ} (hd : d ≤ 2^b) (w : ℕ) (I : Span d) :
    Enough (fraction w) I (levels w b) := by
  let x := fraction w / 2
  obtain ⟨hp,hu⟩ := fraction_ok w
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hbase : 0 ≤ 1 - x := by dsimp [x]; linarith
  have hplus : 0 < 1 + x := by linarith
  have hrecip : 1 - x ≤ 1 / (1 + x) := by
    apply (le_div_iff₀ hplus).2
    nlinarith [sq_nonneg x]
  have hxmul : ((4*(w+1):ℕ):ℝ) * x = 7/5 := by
    have hw : (w:ℝ) + 1 ≠ 0 := by positivity
    dsimp [x, fraction]
    push_cast
    field_simp [hw]
    ring
  have hden : 2 ≤ (1 + x)^(4*(w+1)) := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ x) _)
    rw [hxmul]
    norm_num
  have hhalf : (1 - x)^(4*(w+1)) ≤ 1/2 := by
    calc
      _ ≤ (1 / (1 + x))^(4*(w+1)) := pow_le_pow_left₀ hbase hrecip _
      _ = 1 / (1 + x)^(4*(w+1)) := by rw [div_pow, one_pow]
      _ ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hden
  have hl : (I.len:ℝ) ≤ (2:ℝ)^b := by
    exact_mod_cast (Nat.sub_le _ _).trans (I.bound.trans hd)
  change (1 - x)^(levels w b) * (I.len:ℝ) < 1
  rw [levels, pow_mul]
  calc
    _ ≤ (1/2:ℝ)^(b+1) * (2:ℝ)^b :=
      mul_le_mul (pow_le_pow_left₀ (pow_nonneg hbase _) hhalf _) hl
        (by positivity) (by positivity)
    _ < 1 := by rw [pow_succ', mul_assoc, ← mul_pow]; norm_num

end PathPrinting.Blocks.Outer
