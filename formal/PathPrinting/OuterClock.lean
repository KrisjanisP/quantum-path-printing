module

public import PathPrinting.OuterPoly
public import PathPrinting.OuterCost

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Kruskal Electrical SimpleGraph Locality Balls Paid Inspection Portal Thin.Grid

def equipment (n w b : ℕ) := settings n w b (1024*bits b)
def rangeCap (w b : ℕ) : ℝ := (base w b:ℝ)^132

variable {n w b k : ℕ}

theorem scale_room (hn : n ≤ 2^k) (hw : w+1 ≤ 2^k) (hb : 5*(k+1) ≤ b) :
    32*(w+1)*n ≤ 2^b := by
  have hl := Nat.mul_le_mul (Nat.mul_le_mul_left 32 hw) hn
  rw [show 32 = 2^5 by decide,← pow_add,← pow_add] at hl
  exact hl.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem clocks_fit (n w b : ℕ) : (equipment n w b).clocks+1 ≤ 2^(40*bits b) := by
  change 1024*bits b+1 ≤ _
  have hl := Nat.mul_le_mul_left 1024 (Nat.lt_two_pow_self (n := bits b))
  have hh : 40 ≤ bits b := by unfold bits; omega
  apply le_trans (show 1024*bits b+1 ≤ 1024*2^bits b by omega)
  rw [show 1024 = 2^10 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem FitsPow.binary {i a : ℕ} (h : FitsPow (base w b) a i) (hw : w+1 ≤ 2^b) :
    a ≤ 2^(3*bits b*i) := by
  rw [pow_mul]
  exact le_trans h (Nat.pow_le_pow_left (base_le hw) _)

theorem clock_room {m : ℕ} {M : ℝ} (hd : FitsPow (base w b) (denom n w b) 32)
    (hw : w+1 ≤ 2^b) (hl : m ≤ 2^b) (hm : M ≤ (2:ℝ)^b) :
    4*rangeCap w b/(equipment n w b).θ * ((m:ℝ)*M) ≤
      (Calibration.clock (equipment n w b).clocks)^2 := by
  have hx : 1048576 ≤ base w b := (base_bounds w b).1
  have h₁ : FitsPow (base w b) (4*(base w b)^132*denom n w b) 165 := by
    rw [FitsPow,show 165 = (1+132)+32 by decide,pow_add,pow_add,pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hd
  have h₂ : 4*rangeCap w b/(equipment n w b).θ ≤ (2:ℝ)^(3*bits b*165) := by
    rw [rangeCap,equipment,settings_theta,one_div,div_inv_eq_mul]
    exact_mod_cast h₁.binary hw
  have hθ : 0 < (equipment n w b).θ := (settings_ok n w b (1024*bits b)).1.pos
  have hD : 0 ≤ rangeCap w b := by unfold rangeCap; positivity
  have hl' : (m:ℝ) ≤ 2^b := by exact_mod_cast hl
  calc
    _ ≤ 4*rangeCap w b/(equipment n w b).θ * ((m:ℝ)*(2:ℝ)^b) := by gcongr
    _ ≤ (2:ℝ)^(3*bits b*165) * (2^b*2^b) := by gcongr
    _ ≤ (Calibration.clock (equipment n w b).clocks)^2 := by
      rw [← pow_add,← pow_add,Calibration.clock,equipment,settings_clocks,← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by unfold bits; omega)

theorem calibrated {G : SimpleGraph (Fin n)} {s t : Fin n} {d : Fin n → ℕ}
    {p : G.Walk s t} (r : Rules n w b (lamps n w b) (rangeCap w b) (equipment n w b))
    (hd : FitsPow (base w b) (denom n w b) 32)
    (hw : Bounded (core G s t) w) (hp : p.length = G.dist s t)
    (hc : Capacity G d) (hm : OnePin.mass (Slots.cut G s (weight d)) ≤ (2:ℝ)^b) :
    ∃ f, World p (equipment n w b) d (rangeCap w b) ((equipment n w b).θ/16)
      (1/((w:ℝ)+1)) f := by
  have hl : p.length ≤ n := by simpa using (p.isPath_of_length_eq_dist hp).length_lt.le
  obtain ⟨hP,hf,_⟩ := settings_ok n w b (1024*bits b)
  exact world hw hp hP hc (by linarith [r.scan]) hf (clock_room hd r.rank (hl.trans r.pins) hm)

end PathPrinting.Blocks.Outer
