module

public import PathPrinting.ArborZeroAction
public import PathPrinting.ArborHomePrice

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n a D r l : ℕ} {A T Z X : Type} {s t : Fin n}
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l}
  {P : Selector.Pinout (digits n) B} {C : Chip (naming n) B T Z}
  (L : Ingress.Leads P C) (W : Word (digits n+Nat.clog 2 D) → Word r)
  (m : Scratch (digits n)) (hne : s ≠ t) (ha : a+22 ≤ digits n)

/-- Every walk turn starts with the selector address zero. The same
convention is used for the last fetch, on the measured source word. -/
def Order.zeroRead (s : Fin n) (ha : a+22 ≤ digits n) :
    {X : Type} → (o : Order n a X) → o.Ready → Event n a X
  | _, .save _, _ => .pure ()
  | _, .flip, _ => .toss
  | _, .walk J, h =>
    let R := J.front (Nat.clog 2 D) (Line.positive ha)
    let v := J.imprint D (Fin.pos s) ha h
    let F := Screen.guard (Line.positive ha) v.2.1
    let c := J.engine h
    let u := L.zeroPulse F s v.2.2 v.1 W
    let z := Reader.Pulse.drive u c (J.fits ha h) m
    let y := L.zeroIndicate F s v.1 W
    .read (⟨z.2.1 + y.1,R.reserve v.1 (Ripple.total J.width J.stages c.cost),
      Ripple.flatten (z.2.2 (Ripple.expand (R.powerOn J.width J.stages r l))),
      R.report J.width J.stages J.post J.null y.2⟩ : Result (R.Floor J.width J.stages r l) _)

def grounded : Feed s t ha D := Feed.install hne ha (Order.zeroRead L W m s ha)

variable [DecidableEq A] [Fintype Z] (hc : C.Fits) (O : A → Word r)
  (hw : ∀ i, W (P.address i) = O i)
include hc hw

theorem Order.zeroRead_eq (o : Order n a X) (h : o.Ready) :
    o.zeroRead L W m s ha h = o.reflectRead L W m s ha h := by
  cases o with
  | save | flip => rfl
  | walk J =>
    change J.Ready at h
    let v := J.imprint D (Fin.pos s) ha h
    let F := Screen.guard (Line.positive ha) v.2.1
    have hf : F.Agrees (naming n) (J.decode D (Fin.pos s) ha h).keep :=
      J.screen_agrees D (Fin.pos s) ha h
    dsimp only [zeroRead,reflectRead,Front.judged]
    rw [L.zeroPulse_eq F s v.2.2 v.1 W hc hf O hw,L.zeroIndicate_eq F s v.1 W hc hf O hw]

theorem Order.zeroRead_fee (o : Order n a X) (h : o.Ready) :
    o.resetFee (Ingress.resetKey P s) h ≤
      2*(digits n+Nat.clog 2 D)*(o.zeroRead L W m s ha h).extra.2 := by
  rw [o.zeroRead_eq L W m ha hc O hw h]
  exact o.resetFee_le L W m ha h

theorem grounded_eq : grounded L W m hne ha = reflected L W m hne ha := by
  funext i
  unfold grounded reflected Feed.install
  split
  · exact Order.zeroRead_eq L W m ha hc O hw _ _
  · rfl

end PathPrinting.Forest.Arbor
