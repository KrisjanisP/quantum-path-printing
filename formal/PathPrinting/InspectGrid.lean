module

public import PathPrinting.InspectScale

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection.Sheet
open Kruskal Electrical Balls

abbrev publicSheet (w H b : ℕ) : Sheet := ⟨w,H,Thin.Grid.bits b⟩

variable {b n w H : ℕ} {c : Sheet}

theorem fit (hn : n ≤ 2^b) (hw : w+1 ≤ 2^b) (hh : H ≤ 2^b) (hb : BinaryHeight H) :
    (publicSheet w H b).Fits n := by
  have hp : 1 ≤ H := by obtain ⟨i,rfl⟩ := hb; exact Nat.one_le_pow _ _ (by decide)
  have hu : (w+1)*H ≤ 2^(2*b) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul hw hh
  obtain ⟨_,hl,hm,_⟩ := levels_bounds hp hu
  exact ⟨by change 8 ≤ 2*b+40; omega,Thin.Grid.grid_input hn,Thin.Grid.grid_input hw,hp,hb,
    hl.trans (by change 2*b+7 ≤ 2*b+40; omega),hm⟩

/-- Polynomial envelopes independent of the chosen distance scale. -/
def slackCap (h : ℕ) := 4*h*(32*h*(33*h)^2*(32*h))
def spanCap (w h : ℕ) := (3*w+1)*slackCap h
def lengthFactor (w h : ℕ) := 512*(w+1)*spanCap w h
def volumeCap (w h U : ℕ) := 1+(3*w+1)*(slackCap h+8*(2*spanCap w h)*U)

theorem Fits.slack (h : c.Fits n) : c.A ≤ slackCap c.h :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 4 h.depth) (allowance_le h.wide)

theorem Fits.span (h : c.Fits n) : c.K ≤ 2*spanCap c.w c.h ∧ c.B ≤ 5*spanCap c.w c.h := by
  have hp : 0 < c.l := h.positive
  have ha : 0 < c.A := by unfold A Thin.slack a Thin.allowance; positivity
  have hm : (3*c.w+1)*c.A ≤ spanCap c.w c.h := Nat.mul_le_mul_left _ h.slack
  refine ⟨(Thin.Grid.up_le (Nat.mul_pos (by positivity) ha)).trans (Nat.mul_le_mul_left _ hm),?_⟩
  rw [B,mul_left_comm]
  exact Nat.mul_le_mul_left _ hm

theorem Fits.length (h : c.Fits n) : c.L ≤ lengthFactor c.w c.h*c.H := by
  have h₀ : (c.w+1)*c.H ≤ 2^c.l := by have := h.path; omega
  have hl : 2^c.l ≤ 256*((c.w+1)*c.H) := (levels_bounds h.pos h₀).2.2.2
  exact (Nat.mul_le_mul hl h.span.1).trans_eq (by unfold lengthFactor; ring)

theorem Fits.volume (h : c.Fits n) (U : ℕ) : c.volume U ≤ volumeCap c.w c.h U := by
  have := h.slack
  have := h.span.1
  unfold Sheet.volume volumeCap
  gcongr

theorem seed_card (c : Sheet) (n : ℕ) : Fintype.card (c.Seed n) = 2^c.tape n := by
  rw [Fintype.card_pi_const,Fintype.card_pi_const,Fintype.card_bool,tape,Nat.mul_comm,pow_mul]

theorem Fits.seed (h : c.Fits n) : Fintype.card (c.Seed n) ≤ 2^(348*c.h^2) := by
  rw [seed_card]
  exact Nat.pow_le_pow_right (by decide) h.cap

end PathPrinting.Blocks.Inspection.Sheet
