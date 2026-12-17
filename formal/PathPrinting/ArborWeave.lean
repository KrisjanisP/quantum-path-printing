module

public import PathPrinting.ArborContact

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n a D r l : ℕ} {A X T Z : Type} {s t : Fin n} {ha : a+22 ≤ digits n}
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l}
  (P : Selector.Pinout (digits n) B) (C : Chip (naming n) B T Z)
  (W : Word (digits n+Nat.clog 2 D) → Word r) (m : Scratch (digits n)) (hne : s ≠ t)

def spread (n D l : ℕ) := Chip.factor (digits n) (Nat.clog 2 D) l

theorem spread_pos (n D l : ℕ) : 1 ≤ spread n D l := by
  unfold spread Chip.factor
  omega

def Order.weave (s : Fin n) (ha : a+22 ≤ digits n) :
    {X : Type} → (o : Order n a X) → o.Ready → Event n a X
  | _, .save _, _ => .pure ()
  | _, .flip, _ => .toss
  | _, .walk L, h =>
    let R := L.front (Nat.clog 2 D) (Line.positive ha)
    .read (R.contact s P C W (L.decode D (Fin.pos s) ha h)
      (L.engine h) (L.fits ha h) m L.post L.null)

def woven (i : Index s t ha D) : Event n a (Output i) :=
  if h : opOK i then (job i).weave P C W m s ha (order_sound s t _ D ⊥ hne ha i h).ready
    else (job i).unused

variable [Fintype Z] (hc : C.Fits) (hD : D ≤ population n)
include hc hD

theorem Order.weave_spec (s : Fin n) (ha : a+22 ≤ digits n) (o : Order n a X) (h : o.Ready) :
    let x := o.route s ha P W m h
    let y := o.weave P C W m s ha h
    Reader.Within (spread n D l) x.fee y.fee ∧ y = x.retag y.fee := by
  cases o with
  | save | flip => exact ⟨Reader.Within.zero,rfl⟩
  | walk L =>
    have he := Front.contact_spec s P C W _ (L.decode D (Fin.pos s) ha h)
      (L.engine h) (L.fits ha h) m L.post L.null hc (L.span_le hD ha h _)
    exact ⟨he.1,congrArg Event.read he.2⟩

theorem woven_spec (i : Index s t ha D) :
    let x := gated s t ha P W m hne i
    let y := woven P C W m hne i
    Reader.Within (spread n D l) x.fee y.fee ∧ y = x.retag y.fee := by
  unfold woven gated
  by_cases hi : opOK i
  · rw [dite_eq_left hi,dite_eq_left hi]
    exact Order.weave_spec P C W m hc hD s ha _ _
  · rw [dite_eq_right hi,dite_eq_right hi]
    exact ⟨⟨rfl,Nat.le_mul_of_pos_left _ (spread_pos n D l)⟩,(Event.retag_self _).symm⟩

def Charged (ha : a+22 ≤ digits n) := ∀ i, (woven P C W m hne (ha := ha) i).Normal

theorem charged (h : Energized P W m hne ha) : Charged P C W m hne ha := by
  intro i
  rw [(woven_spec P C W m hne hc hD i).2,Event.retag_normal]
  exact h i

theorem woven_sample (h : Energized P W m hne ha) (g : Charged P C W m hne ha)
    (i : Index s t ha D) :
    (woven P C W m hne i).sample (g i) = (gated s t ha P W m hne i).sample (h i) := by
  suffices ∀ hn : (woven P C W m hne i).Normal,
      (woven P C W m hne i).sample hn = (gated s t ha P W m hne i).sample (h i) from this _
  rw [(woven_spec P C W m hne hc hD i).2]
  intro _
  exact Event.retag_sample _ _ (h i)

end PathPrinting.Forest.Arbor
