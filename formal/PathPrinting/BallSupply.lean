module

public import PathPrinting.BallOrder
public import PathPrinting.BallSurvey
public import PathPrinting.BallNode

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Locality SimpleGraph GraphFlow Paid
open scoped GraphFlow

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t x y : V} {p : G.Walk s t}
  {b A : ℕ} {α : ℝ} {c : V → ℕ} {P : Settings}
  {f : Span p.length → V → ℝ} {I : Span p.length}

def Settings.serve (P : Settings) (G : SimpleGraph V) (c : V → ℕ) (b A : ℕ) :
    Service V :=
  fun x y => (P.order G c x y).seq fun H =>
    (P.calibrate G c x y (16*H)).seq fun r => P.surveyAt G c b A x y H r.1

theorem Window.serve (W : Window p b A α I.left I.right x y)
    (h : P.Ready b A α) (hc : Capacity G c)
    (hp : Profiles p (P.radius b α) (P.θ/4) P.γ f) (hcap : P.cap b α G s c p.length)
    (hL : 4*(p.length:ℝ) ≤ (2:ℝ)^P.levels) :
    Meets (P.serve G c b A x y) (Divider p b A I.left I.right (fraction P.γ))
      (P.factor*P.fee b α c f I) P.risk := by
  let T := P.fee b α c f I
  have he : P.factor*T = ((P.levels:ℝ)+1)*T + (T + 4*P.draws*T) := by
    unfold Settings.factor
    ring
  rw [he]
  apply (W.order (I := I) h hc hp hcap hL).seq (add_nonneg h.batch h.selection)
  intro H hH
  obtain ⟨hx,hy⟩ := W.pins (I := I) P
  have hh : 0 < (H:ℝ) := W.length_pos.trans_le hH.lower
  have hu : ((16*H : ℕ):ℝ) ≤ P.radius b α*I.len := by
    push_cast
    exact P.scale_le b α hH (by positivity)
  have hv : 0 < H := by exact_mod_cast hh
  apply (h.calibrate (I := I) hc hp hcap (by omega : 1 ≤ 16*H) hu hx hy).seq h.selection
  intro r hr
  exact W.surveyAt hH h hc hr

variable [LinearOrder V]

def Settings.ask (P : Settings) (G : SimpleGraph V) (c : V → ℕ) (b A : ℕ) (α : ℝ) :=
  node G b A α (P.serve G c b A)

theorem Promise.reliable (hw : Promise p b A α)
    (h : P.Ready b A α) (hc : Capacity G c)
    (hp : Profiles p (P.radius b α) (P.θ/4) P.γ f) (hcap : P.cap b α G s c p.length)
    (hL : 4*(p.length:ℝ) ≤ (2:ℝ)^P.levels) :
    Reliable (P.ask G c b A α) p b A (baseRadius b α) (fraction P.γ)
      (fun I => P.factor*P.fee b α c f I) P.risk := by
  have hγ : P.γ ≤ 1 := h.small.trans
    (threshold_bounds hw.pos hw.small (hw.radius.trans hw.bound) b).2
  have hf : fraction P.γ ≤ 1 := by unfold fraction; nlinarith [P.pos]
  apply hw.node hf h.nonneg
  · intro I
    exact mul_nonneg (by unfold Settings.factor; positivity) (P.fee_nonneg _ _ _ _ I)
  · intro I x y W
    exact W.serve (I := I) h hc hp hcap hL

end PathPrinting.Balls
