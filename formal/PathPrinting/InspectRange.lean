module

public import PathPrinting.InspectGrid

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection.Sheet
open Kruskal Electrical SimpleGraph Balls
variable {c : Sheet} {n U : ℕ} {P : Settings} {m : ℝ}

def multiplier (w h U : ℕ) :=
  volumeCap w h 1*((2*w+3)*volumeCap w h U)

def tariff (w h U : ℕ) (P : Settings) :=
  (h:ℝ)*rowCharge (5*spanCap w h) (h+h+h)
    (effort P (multiplier w h U*(16*lengthFactor w h/P.θ)))

theorem tariff_nonneg (w h U : ℕ) (P : Settings) :
    0 ≤ tariff w h U P := by unfold tariff rowCharge effort; positivity

theorem Fits.invoice_le (h : c.Fits n) (hP : Precision P) (U : ℕ) (hm : 0 ≤ m) :
    c.invoice U P m ≤ tariff c.w c.h U P*Real.sqrt (c.H*m) := by
  have hθ := hP.pos
  have hv : c.volume 1*c.overlap U ≤ multiplier c.w c.h U :=
    Nat.mul_le_mul (h.volume 1) (Nat.mul_le_mul_left _ (h.volume U))
  have hl := h.length
  have hb := h.span.2
  have hd := h.depth
  let Z := (multiplier c.w c.h U:ℝ)*(16*lengthFactor c.w c.h/P.θ)
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hbase : (((c.volume 1*c.overlap U:ℕ):ℝ)*(16*c.L/P.θ*m)) ≤ Z*(c.H*m) := by
    calc
      _ ≤ (multiplier c.w c.h U:ℝ)*(16*((lengthFactor c.w c.h*c.H:ℕ):ℝ)/P.θ*m) := by
        gcongr
      _ = _ := by rw [Nat.cast_mul]; unfold Z; ring
  calc
    _ ≤ (c.h:ℝ)*rowCharge (5*spanCap c.w c.h) c.d (effort P (Z*(c.H*m))) := by
      unfold invoice rowCharge effort
      gcongr
    _ = _ := by
      unfold tariff rowCharge effort d
      rw [Real.sqrt_mul hz]
      unfold Z
      ring

namespace Station
variable [NeZero n] {s : c.Station n} {C : Dial (Fin n)} {D : SimpleGraph (Fin n)}
    {a b : Fin n} {A A' : ℝ}

theorem Budget.mono (h : s.Budget C D a b A) (ha : A ≤ A') : s.Budget C D a b A' := by
  refine ⟨h.1.trans ha,?_⟩
  intro z hz p hb hl
  obtain ⟨w,hw,hc⟩ := h.2 z hz p hb hl
  exact ⟨w,hw,hc.trans ha⟩

end Station
end PathPrinting.Blocks.Inspection.Sheet
