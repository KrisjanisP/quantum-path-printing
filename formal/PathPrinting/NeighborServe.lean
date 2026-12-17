module

public import PathPrinting.NeighborSurvey
public import PathPrinting.BallSupply

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Locality SimpleGraph Paid

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {s t x y : V}
  {p : G.Walk s t} {b A : ℕ} {α : ℝ} {c : V → ℕ} {P : Settings} {B : Bank V c}
  {f : Span p.length → V → ℝ} {I : Span p.length}

def Settings.serveSlots (P : Settings) (B : Bank V c) (r : ℕ)
    (G : SimpleGraph V) (b A : ℕ) : Service V :=
  fun x y => (P.order G c x y).seq fun H =>
    (P.calibrate G c x y (16*H)).seq fun q => P.probeSlots B r G b A x y H q.1

theorem Window.serveSlots (W : Window p b A α I.left I.right x y)
    (h : P.Ready b A α) (hc : Capacity G c) (hB : CoversGraph B G) (r : ℕ)
    (hp : Profiles p (P.radius b α) (P.θ/4) P.γ f) (hcap : P.cap b α G s c p.length)
    (hL : 4*(p.length:ℝ) ≤ (2:ℝ)^P.levels) :
    let T := P.fee b α c f I
    Meets (P.serveSlots B r G b A x y) (Divider p b A I.left I.right (fraction P.γ))
      (P.factor*T + surveyCalls b A P.draws*(10*r*T))
      (P.risk + surveyCalls b A P.draws*(3/4:ℝ)^r) := by
  intro T
  have he : P.factor*T + surveyCalls b A P.draws*(10*r*T) =
      ((P.levels:ℝ)+1)*T + (T + (4*P.draws*T + surveyCalls b A P.draws*(10*r*T))) := by
    unfold Settings.factor
    ring
  have hr := add_nonneg h.selection (mul_nonneg (surveyCalls_nonneg b A P.draws)
    (show 0 ≤ (3/4:ℝ)^r by positivity))
  rw [he,Settings.risk,add_assoc _ (P.batchRisk+P.selectionRisk),add_assoc P.batchRisk]
  apply (W.order (I := I) h hc hp hcap hL).seq (add_nonneg h.batch hr)
  intro H hH
  obtain ⟨hx,hy⟩ := W.pins (I := I) P
  have hh : 0 < (H:ℝ) := W.length_pos.trans_le hH.lower
  have hu : ((16*H : ℕ):ℝ) ≤ P.radius b α*I.len := by
    push_cast
    exact P.scale_le b α hH (by positivity)
  have hv : 0 < H := by exact_mod_cast hh
  apply (h.calibrate (I := I) hc hp hcap (by omega : 1 ≤ 16*H) hu hx hy).seq hr
  intro q hq
  exact W.probeSlots hH h hc hB r hq

end PathPrinting.Balls
