module

public import PathPrinting.InspectGrid

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection.Sheet
open Kruskal Electrical Balls
variable {c : Sheet} {n : ℕ} {P : Settings}

def samples (w h n k : ℕ) :=
  let B := 5*spanCap w h
  1+h*n*(B*(B+1)*(h+h+h+1)*((k+1)*2))

theorem Fits.errors (h : c.Fits n) (hP : Precision P)
    (hη : samples c.w c.h n P.clocks*P.η ≤ 1/(2:ℝ)^(20*c.h)) :
    P.η ≤ 1/(2:ℝ)^(20*c.h) ∧ c.risk P n ≤ 1/(2:ℝ)^(20*c.h) := by
  have hr := hP.risk
  have hb : (c.B:ℝ) ≤ 5*(spanCap c.w c.h:ℝ) := by exact_mod_cast h.span.2
  have hd : (c.l:ℝ) ≤ c.h := by exact_mod_cast h.depth
  unfold samples at hη
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at hη
  rw [add_mul,one_mul] at hη
  constructor
  · apply le_trans _ hη
    exact le_add_of_nonneg_right (by positivity)
  · apply le_trans _ hη
    refine le_trans ?_ (le_add_of_nonneg_left hr.le)
    unfold risk Settings.batchRisk Schedule.Index d
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    push_cast
    calc
      _ = (c.l:ℝ)*n*(c.B*((c.B:ℝ)+1)*(c.h+c.h+c.h+1:ℝ)*((P.clocks+1:ℝ)*2))*P.η := by ring
      _ ≤ (c.h:ℝ)*n*((5*(spanCap c.w c.h:ℝ))*(5*spanCap c.w c.h+1)*
        (c.h+c.h+c.h+1:ℝ)*((P.clocks+1:ℝ)*2))*P.η := by gcongr

end PathPrinting.Blocks.Inspection.Sheet
