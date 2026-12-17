module

public import PathPrinting.ArborJudged

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n a D r l : ℕ} {X A T Z : Type}

namespace Line
variable (J : Line n a X) (D : ℕ) (hn : 0 < n) (ha : a+22 ≤ digits n) (h : J.Ready)

/-- Split the request into panel data and the two classical masks.
The interpreted keep and mark functions appear only in the proof. -/
def imprint : Panel n (digits n) (Nat.clog 2 D)
    (J.front (Nat.clog 2 D) (positive ha)).span × MaskFields (population n) (a+5) J.T :=
  let R := J.front (Nat.clog 2 D) (positive ha)
  let b := J.encode D hn ha h R.panel
  let v := (SeedWalk.joinDigits (1+2*(1+digits n)) (maskWidth (population n) a)).symm b
  ((Panel.codec (naming n) hn (Nat.clog 2 D) R.span).get v.1,(maskCodec h.scale ha).get v.2)

theorem imprint_eq :
    J.imprint D hn ha h =
      ((J.front (Nat.clog 2 D) (positive ha)).panel,J.mask.numbered,J.pins.data.numbered) := by
  simp only [imprint,encode,Equiv.symm_apply_apply,FieldCodec.get_put]

theorem imprint_agrees (x : Fin n) :
    (Halo.targets (population n) (J.imprint D hn ha h).2.2 (Nat.clog 2 D)).bit
      (Fin.castLE (naming n) x) = (J.decode D hn ha h).mark x :=
  Halo.targets_bit _ _ _ _

end Line

def turnFactor (n a D r l : ℕ) := gain n a D l + Halo.allowance (digits n) r l

theorem turnFactor_pos (n a D r l : ℕ) : 1 ≤ turnFactor n a D r l :=
  (gain_pos n a D l).trans (Nat.le_add_right _ _)

variable {B : Adapter (Fin n) A (Nat.clog 2 D) r l}
  {P : Selector.Pinout (digits n) B} {C : Chip (naming n) B T Z}
  (L : Ingress.Leads P C) (W : Word (digits n+Nat.clog 2 D) → Word r)
  (m : Scratch (digits n))

def Order.reflectRead (s : Fin n) (ha : a+22 ≤ digits n) :
    {X : Type} → (o : Order n a X) → o.Ready → Event n a X
  | _, .save _, _ => .pure ()
  | _, .flip, _ => .toss
  | _, .walk J, h =>
    let R := J.front (Nat.clog 2 D) (Line.positive ha)
    let v := J.imprint D (Fin.pos s) ha h
    .read (R.judged L s W (Screen.guard (Line.positive ha) v.2.1) v.2.2 v.1
      (J.engine h) (J.fits ha h) m J.post J.null)

theorem Order.reflectRead_spec [Fintype Z] (hc : C.Fits) (hD : D ≤ population n) (s : Fin n)
    (ha : a+22 ≤ digits n) (o : Order n a X) (h : o.Ready) :
    let x := o.route s ha P W m h
    let y := o.reflectRead L W m s ha h
    Reader.Within (turnFactor n a D r l) x.fee y.fee ∧ y = x.retag y.fee := by
  cases o with
  | save | flip => exact ⟨Reader.Within.zero,rfl⟩
  | walk J =>
    change J.Ready at h
    let v := J.imprint D (Fin.pos s) ha h
    have he := Front.judged_spec L s W (Screen.guard (Line.positive ha) v.2.1)
      v.2.2 _ (J.engine h) (J.fits ha h) m J.post J.null hc
      (J.decode D (Fin.pos s) ha h) (J.screen_agrees D (Fin.pos s) ha h)
      (J.imprint_agrees D (Fin.pos s) ha h) (by omega) (J.span_le hD ha h _)
      (Screen.guard_length ha _ _)
    exact ⟨he.1,congrArg Event.read he.2⟩

end PathPrinting.Forest.Arbor
