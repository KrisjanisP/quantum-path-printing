module

public import PathPrinting.OuterPrecision
public import PathPrinting.OuterRadius

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Thin.Grid

/-- Polynomial scale, independent of the order tag, graph and distance. -/
def base (w b : ℕ) := 1048576*(w+1)*bits b

variable {X a c i j w b : ℕ}

theorem base_bounds (w b : ℕ) : 1048576 ≤ base w b ∧ w+1 ≤ base w b ∧ bits b ≤ base w b := by
  have hh : 1 ≤ bits b := by unfold bits; omega
  have hw : w+1 ≤ 1048576*(w+1) := Nat.le_mul_of_pos_left _ (by decide)
  have h := Nat.le_mul_of_pos_right (1048576*(w+1)) hh
  exact ⟨(by unfold base; omega),hw.trans h,Nat.le_mul_of_pos_left _ (by positivity)⟩

theorem base_le (hw : w+1 ≤ 2^b) : base w b ≤ 2^(3*bits b) := by
  have hc : 1048576 ≤ 2^bits b := Nat.pow_le_pow_right (n := 2) (by decide)
    (by unfold bits; omega : 20 ≤ bits b)
  rw [show 3*bits b = bits b+bits b+bits b by omega,pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul hc (grid_input hw)) Nat.lt_two_pow_self.le

/-- Small certificates for the exponents in the public invoice. -/
def FitsPow (X a i : ℕ) := a ≤ X^i

namespace FitsPow

theorem one (h : a ≤ X) : FitsPow X a 1 := by simpa [FitsPow]

theorem mul (ha : FitsPow X a i) (hc : FitsPow X c j) : FitsPow X (a*c) (i+j) := by
  rw [FitsPow,pow_add]
  exact Nat.mul_le_mul ha hc

theorem pow (ha : FitsPow X a i) (k : ℕ) : FitsPow X (a^k) (i*k) := by
  rw [FitsPow,pow_mul]
  exact Nat.pow_le_pow_left ha _

theorem pad (ha : FitsPow X a i) (h : 2 ≤ X) (hij : i ≤ j) : FitsPow X a j :=
  le_trans ha (Nat.pow_le_pow_right (by omega) hij)

theorem add (ha : FitsPow X a i) (hc : FitsPow X c j) (h : 2 ≤ X) :
    FitsPow X (a+c) (max i j+1) := by
  rw [FitsPow,pow_succ]
  apply le_trans _ (Nat.mul_le_mul_left _ h)
  rw [Nat.mul_two]
  exact Nat.add_le_add (ha.pad h (le_max_left _ _)) (hc.pad h (le_max_right _ _))

theorem up (ha : FitsPow X a i) (h : 2 ≤ X) : FitsPow X (Thin.up a) (i+1) := by
  rw [FitsPow,pow_succ,mul_comm]
  by_cases hn : a = 0
  · subst a
    rw [Thin.up,Nat.clog_of_right_le_one (by decide),pow_zero]
    exact Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
  exact (up_le (Nat.pos_of_ne_zero hn)).trans (Nat.mul_le_mul h ha)

end FitsPow

theorem basic (n w b : ℕ) :
    FitsPow (base w b) (grid n w 1 b).cap 1 ∧
    FitsPow (base w b) (grid n w 1 b).a 4 ∧
    FitsPow (base w b) (grid n w 1 b).A 7 := by
  let c := grid n w 1 b
  let X := base w b
  have hh : 1 ≤ bits b := by unfold bits; omega
  have hu : 64*c.cap ≤ X := by
    change 64*(2^(steps w+1)*(32*bits b)) ≤ 1048576*(w+1)*bits b
    rw [pow_succ]
    exact (Nat.mul_le_mul_left 64 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (steps_width w).2))).trans (by ring_nf; omega)
  have ht : c.T/c.g+1 ≤ X := by
    have h₁ : 1048576*bits b ≤ X := by
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega : 0 < w+1))
    exact (Nat.add_le_add_right (Nat.div_le_self _ _) _).trans
      (show 32*bits b+1 ≤ X by omega)
  have hc := FitsPow.one (show c.cap ≤ X by omega)
  have hg := FitsPow.one ((grid_slack n w 1 b).2.trans hu)
  have ha : FitsPow X c.a 4 := (hg.mul ((FitsPow.one ht).pow 2)).mul hg
  have hx : 1048576 ≤ X := (base_bounds w b).1
  exact ⟨hc,ha,((FitsPow.one (by omega : 4 ≤ X)).mul
    ((FitsPow.one (by omega : 2 ≤ X)).mul hc)).mul ha⟩

end PathPrinting.Blocks.Outer
