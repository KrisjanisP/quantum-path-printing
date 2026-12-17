module

public import PathPrinting.OffsetEnvelope
public import PathPrinting.ShotWindow
public import PathPrinting.PortPad

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Beam
open Physical Ten

/-- The control, home address, floor and deletion-mask scratch. -/
abbrev Device (A : Type) (s : Setting) (u p r l : ℕ) :=
  Bool × A × Floor s.J s.a (u+1+(p+s.q)) r l × CutSweep.Work (u+u) (2*s.deleted)

theorem Setting.device {A : Type} [Fintype A] {s : Setting} {z : Bounds} {u p r l : ℕ}
    (h : s.Within z) (hn : 1 ≤ z.N) (hu : u ≤ z.N) (hp : p ≤ z.N)
    (ha : Fintype.card A ≤ 2^(2*z.N)) :
    Fintype.card (Device A s u p r l) ≤ 2^(3960*z.N + 4*z.depth + r*(l+1)) := by
  have hf := (h.fit hn u p r l).2.1
  change Fintype.card
    (Bool × A × Floor s.J s.a (u+1+(p+s.q)) r l × CutSweep.Work (u+u) (2*s.deleted)) ≤ _
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_prod,Fintype.card_prod,CutSweep.work_card]
  apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul ha (Nat.mul_le_mul_right _ hf))).trans
  rw [show 2 * (2^(2*z.N) *
      (2^(131*(30*z.N) + 2*(u+1+(p+s.q)) + r*(l+1)) * 2^(u+u+2*(2*s.deleted)+3))) =
      2^(1 + (2*z.N + ((131*(30*z.N) + 2*(u+1+(p+s.q)) + r*(l+1)) +
        (u+u+2*(2*s.deleted)+3)))) by simp only [pow_add,pow_one]]
  apply Nat.pow_le_pow_right (by decide)
  have hq := h.2.2.1
  have hd := h.2.2.2
  omega

theorem port_width {D n : ℕ} {R : Rules} {g : ℕ} {β α : ℝ}
    (h : Public R g n β α) (hD : D ≤ n) : portWidth D ≤ size n := by
  have hm : max 2 D ≤ 2*n := max_le (by have := h.order; omega) (by omega)
  apply Nat.clog_le_of_le_pow
  exact hm.trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (logs h.order).2.1))

variable {V : Type} [Fintype V] {s : Setting} {z : Bounds} {u p : ℕ}

theorem Setting.device_direct (h : s.Within z) (hn : 1 ≤ z.N) (hu : u ≤ z.N) (hp : p ≤ z.N)
    (hV : Fintype.card V ≤ 2^u) :
    Fintype.card (Device (Physical.Request V p) s u p (1+(u+p)) 0) ≤
      2^(3960*z.N + 4*z.depth + (1+(u+p))) := by
  have hA := request_width (hV.trans (Nat.pow_le_pow_right (by decide) hu)) hp
  simpa only [Nat.zero_add,Nat.mul_one] using Setting.device (r := 1+(u+p)) (l := 0) h hn hu hp hA

theorem Setting.device_list (h : s.Within z) (hn : 1 ≤ z.N) (hu : u ≤ z.N) (hp : p ≤ z.N)
    (hV : Fintype.card V ≤ 2^u) :
    Fintype.card (Device (Physical.Request V p) s u p (1+u) (2^p)) ≤
      2^(3960*z.N + 4*z.depth + (1+u)*(2^p+1)) :=
  Setting.device h hn hu hp (request_width (hV.trans (Nat.pow_le_pow_right (by decide) hu)) hp)

theorem Setting.device_matrix (h : s.Within z) (hn : 1 ≤ z.N) (hu : u ≤ z.N) (hp : p ≤ z.N)
    (hV : Fintype.card V ≤ 2^u) :
    Fintype.card (Device (V × V) s u p 1 0) ≤ 2^(3960*z.N + 4*z.depth + 1) := by
  have hA := matrix_width (hV.trans (Nat.pow_le_pow_right (by decide) hu))
  simpa only [Nat.zero_add,Nat.mul_one] using Setting.device (r := 1) (l := 0) h hn hu hp hA

end PathPrinting.Electrical.Beam
