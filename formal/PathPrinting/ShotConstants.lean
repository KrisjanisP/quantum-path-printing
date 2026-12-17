module

public import PathPrinting.LightRoot

@[expose] public section
namespace PathPrinting.Electrical.Board

/-- Rational parameters for the fixed shot thresholds. -/
structure Tuning where
  q : ℚ
  gamma : ℚ
  start : ℚ
  base : ℚ

namespace Tuning

def angle (t : Tuning) : ℚ := t.q/1024/16

def small (t : Tuning) : ℚ := t.gamma^2/2^14

def width (t : Tuning) : ℚ := t.angle*t.small/128

def reject (t : Tuning) : ℚ :=
  let d := t.width*t.gamma/(2*t.start)
  (t.gamma/4096*d^2)^2/2

def balance (t : Tuning) : ℚ := t.q/1024*t.gamma^2/64

structure Models (t : Tuning) (R : Rules) : Prop where
  quota : (t.q : ℝ) = R.q
  gamma : (t.gamma : ℝ) = R.γ
  start : (t.start : ℝ) = R.D₀
  base : (t.base : ℝ) = R.B₀

namespace Models

variable {t : Tuning} {R : Rules} (h : t.Models R)
include h

theorem angle : (t.angle : ℝ) = turn R.q := by
  unfold Tuning.angle turn
  push_cast
  rw [h.quota]

theorem small : (t.small : ℝ) = R.a := by
  unfold Tuning.small Rules.a
  push_cast
  rw [h.gamma]

theorem width : (t.width : ℝ) = R.b := by
  unfold Tuning.width Rules.b
  push_cast
  rw [h.angle,h.small]

theorem reject : (t.reject : ℝ) = R.rate := by
  unfold Tuning.reject Rules.rate rejectRate passageRate Rules.d
  dsimp only
  push_cast
  rw [h.width,h.gamma,h.start]

theorem balance : (t.balance : ℝ) = margin R.q R.γ := by
  unfold Tuning.balance margin
  push_cast
  rw [h.quota,h.gamma]

end Models

/-- Compute the root quota, the dyadic base and the fixed initial cutoff. -/
def ofPowers (e g k : ℕ) : Tuning :=
  let β := (1/2 : ℚ)^e
  let γ := (1/2 : ℚ)^g
  let q := β*(β/(32+33*β))*γ/16384
  let θ := q/1024/16
  let C := 4096*1/(γ*(θ/128/2))/γ
  ⟨q,γ,max 2 (max (100/(θ/128)) (32*8*C/15)),2^k⟩

theorem ofPowers_models {e g k : ℕ} {R : Rules}
    (hq : R.q = quota (rootDensity ((1/2 : ℝ)^e)) R.γ)
    (hg : R.γ = (1/2 : ℝ)^g) (hb : R.B₀ = 2^k)
    (hd : R.D₀ = max 2 (max (100/(turn R.q/128))
      (32*8*chargeSlope 1 R.γ (fractionFloor R.q)/15))) :
    (Tuning.ofPowers e g k).Models R := by
  have hg' : ((ofPowers e g k).gamma : ℝ) = R.γ := by
    change (((1/2 : ℚ)^g : ℚ) : ℝ) = R.γ
    push_cast
    exact hg.symm
  have hq' : ((ofPowers e g k).q : ℝ) = R.q := by
    let β := (1/2 : ℚ)^e
    change ((β*(β/(32+33*β))*(ofPowers e g k).gamma/16384 : ℚ) : ℝ) = R.q
    dsimp only [β]
    push_cast
    rw [hg']
    exact hq.symm
  have hb' : ((ofPowers e g k).base : ℝ) = R.B₀ := by
    change (((2 : ℚ)^k : ℚ) : ℝ) = R.B₀
    push_cast
    exact hb.symm
  refine ⟨hq',hg',?_,hb'⟩
  let t := ofPowers e g k
  change ((max 2 (max (100/(t.angle/128))
    (32*8*(4096*1/(t.gamma*(t.angle/128/2))/t.gamma)/15)) : ℚ) : ℝ) = R.D₀
  rw [Rat.cast_max,Rat.cast_max]
  unfold Tuning.angle
  push_cast
  rw [hq',hg']
  exact hd.symm

end Tuning
end PathPrinting.Electrical.Board
