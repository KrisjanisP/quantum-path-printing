module

public import PathPrinting.BallFees
public import PathPrinting.BallCalibration
public import PathPrinting.BallScale

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Locality SimpleGraph GraphFlow Paid
open scoped GraphFlow

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t x y : V} {p : G.Walk s t}
  {b A : ℕ} {α : ℝ} {c : V → ℕ} {P : Settings}
  {f : Span p.length → V → ℝ} {I : Span p.length}

def Settings.order (P : Settings) (G : SimpleGraph V) (c : V → ℕ) (x y : V) :
    Paid ℕ :=
  (seek (fun j => (P.calibrate G c x y (2^j)).send Prod.snd) (P.levels+1) 0).send P.height

/-- The profile need only cover scales up to 8 times the interval
length in the preliminary scan. The shared scale is returned as an
integer so that the later padded slot layouts have integral sizes. -/
theorem Window.order (W : Window p b A α I.left I.right x y)
    (h : P.Ready b A α) (hc : Capacity G c)
    (hp : Profiles p (P.radius b α) (P.θ/4) P.γ f) (hcap : P.cap b α G s c p.length)
    (hL : 4*(p.length:ℝ) ≤ (2:ℝ)^P.levels) :
    Meets (P.order G c x y) (fun H => Scale P.γ I.len H)
      (((P.levels:ℝ)+1)*P.fee b α c f I) (((P.levels:ℝ)+1)*P.batchRisk) := by
  have hl := W.long
  obtain ⟨R,hR,_,hr⟩ := W.promise.representatives I.bound (by omega)
    W.leftNear W.rightNear h.small
  have hmin : (1:ℝ) ≤ I.len := by exact_mod_cast I.pos
  have hmax : max 1 R ≤ 2*(I.len:ℝ) := by
    change R ≤ (1+α/4)*(I.len:ℝ) at hr
    exact max_le (by linarith) (by nlinarith [W.promise.small])
  have hlen : (I.len:ℝ) ≤ p.length := by
    exact_mod_cast (Nat.sub_le _ _).trans I.bound
  have hb : 2*max 1 R ≤ (2:ℝ)^P.levels := by linarith
  obtain ⟨hx,hy⟩ := W.pins (I := I) P
  have hread (j : ℕ) (hj : (2:ℝ)^j ≤ 4*max 1 R) :
      Meets ((P.calibrate G c x y (2^j)).send Prod.snd)
        (Accurate G x y ((2:ℝ)^j) (2*P.θ)) (P.fee b α c f I) P.batchRisk := by
    have hu : ((2^j:ℕ):ℝ) ≤ P.radius b α * I.len := by
      push_cast
      exact le_trans (by linarith : (2:ℝ)^j ≤ 8*I.len) (P.unit_le _ _ (by positivity))
    have hh := h.calibrate (I := I) hc hp hcap (one_le_pow₀ (by decide)) hu hx hy
    apply hh.send
    intro r hr
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hr.2.1
  have he : 2*P.θ < 1/24 := by linarith [h.upper]
  apply (seek_spec hR he (P.fee_nonneg _ _ _ _ _) h.batch hb hread).send
  rintro j ⟨hj,hj'⟩
  rw [P.height_eq]
  exact W.scale P.pos h.small hR hj hj'

end PathPrinting.Balls
