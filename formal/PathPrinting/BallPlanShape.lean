module

public import PathPrinting.BallSchedule

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Schedule

def marginSize (α γ : ℝ) :=
  min (min (min (min (1/100) ((fraction γ/8)/5))
    ((α*γ/10000)/5)) ((γ^2/10000)/5)) ((γ^2/80000)^2)

/-- Use the next power with one bit of slack. This also covers zero
and negative targets without a special-case minimum exponent. -/
def above (x : ℝ) := Nat.clog 2 ⌈x⌉₊ + 1

theorem above_lt (x : ℝ) : x < (2:ℝ)^above x := by
  have hl : x ≤ (2:ℝ)^Nat.clog 2 ⌈x⌉₊ :=
    (Nat.le_ceil x).trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈x⌉₊)
  rw [above,pow_succ]
  exact hl.trans_lt (lt_mul_of_one_lt_right (by positivity) (by norm_num))

def Settings.testCount (P : Settings) : ℝ :=
  1 + ((P.levels:ℝ)+2)*Fintype.card (Index P.clocks)+3*P.draws

/-- In contrast to readiness, these equations fix the sizes *from
above* as well. The argument δ here is the budget for a single node. -/
structure Settings.Planned (P : Settings) (b : ℕ) (α : ℝ) (N : ℕ) (M δ : ℝ) : Prop where
  margin : P.θ = marginSize α P.γ
  precision : P.bits = above (16/P.θ)
  levels : P.levels = above (4*(N:ℝ))
  clocks : P.clocks = above (4*P.radius b α/P.θ * ((N:ℝ)*M))
  draws : P.draws = trialCount P.γ (δ/2)
  error : P.η = δ/(2*P.testCount)
  shots : P.shots = 1 + Nat.ceil (Real.log (2/P.η)/(2*(P.θ/8)^2))

end PathPrinting.Balls
