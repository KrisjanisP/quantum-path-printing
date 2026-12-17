module

public import PathPrinting.ArborStepWindow
public import PathPrinting.ArborStepSite
public import PathPrinting.ArborProbePocket
public import PathPrinting.PairDigits

@[expose] public section
namespace PathPrinting.Dialogue.Stepper
open Forest

variable {Ω S A : Type} {q : Menu Ω} {m w : ℕ}

def wrap (p : Stepper q A S) (c : Pocket S m) (hw : m ≤ w) :
    Stepper q A (Fin w → Bool) := (p.stow c).pad hw

theorem Realizes.wrap {p : Stepper q A S} {t : Dialogue q A} (h : p.Realizes t)
    (c : Pocket S m) (hw : m ≤ w) : (p.wrap c hw).Realizes t := (h.stow c).pad hw

end PathPrinting.Dialogue.Stepper

namespace PathPrinting.Forest.Arbor
open Dialogue Terminal

abbrev parcelWidth (n a : ℕ) := replyWidth a * digits n
abbrev Parcel (n a : ℕ) := Fin (parcelWidth n a) → Bool

theorem parcel_room (n a : ℕ) : 600*digits n ≤ parcelWidth n a :=
  Nat.mul_le_mul_right _ (by unfold replyWidth tapeWidth; omega)

theorem small_parcel (n a : ℕ) : 200*digits n ≤ parcelWidth n a :=
  (Nat.mul_le_mul_right _ (show 200 ≤ 600 by decide)).trans (parcel_room n a)

variable {n a : ℕ} (b : Setup (Fin n)) (c : Fin n → ℕ) (ha : a+20 ≤ digits n)

def scaleBox : ConsoleStep b c a ℕ (Parcel n a) :=
  let N := population n
  let k := terminalCount (scaleCap N+1) (probeLimit N) (N^a)
  (scaleStep b c a k).wrap
    (scalePocket N k (digits n) (terminalCaps b ha).2.2.1 (terminalCaps b ha).1
      (terminalCaps b ha).2.1)
    ((scaleSpan_le (by exact le_trans (by omega : 20 ≤ a+20) ha)).trans (small_parcel n a))

theorem scaleBox_realizes :
    (scaleBox b c ha).Realizes (countLower b c (.scale : Call (Fin n) a)) :=
  (scaleStep_realizes b c a _).wrap _ _

def rootBox (T : ℕ) (z : Symbol (Fin n) a) : ConsoleStep b c a Bool (Parcel n a) :=
  let N := population n
  let k := terminalCount 1 (probeLimit N) (N^(a+2))
  (rootStep b c T z k).wrap
    (rootPocket N k (digits n) (terminalCaps b ha).2.2.2 (terminalCaps b ha).1)
    ((rootSpan_le (le_trans (by omega : 20 ≤ a+20) ha)).trans (small_parcel n a))

theorem rootBox_realizes (T : ℕ) (z : Symbol (Fin n) a) :
    (rootBox b c ha T z).Realizes (countLower b c (.root T z)) :=
  (rootStep_realizes b c T z _).wrap _ _

include b in
theorem drawWidth (h : a+22 ≤ digits n) :
    1+pairWidth (population n) a ≤ parcelWidth n (a+2) := by
  have hv := pairWidth_le (.nil : (⊥ : SimpleGraph (Fin n)).Walk b.s b.s)
    (a := a) h
  change pairWidth (population n) a ≤ tapeWidth (a+2+3)*digits n at hv
  unfold parcelWidth replyWidth
  rw [Nat.add_mul]
  omega

def drawBox (h : a+22 ≤ digits n) :
    ConsoleStep b c (a+2) (Symbol (Fin n) (a+2)) (Parcel n (a+2)) :=
  (issueStep b c (.draw : Op b c (a+2))).wrap
    (Pocket.ofCodec (FieldCodec.ofEquiv (pairDigits (population n) a))).opt
    (drawWidth b h)

theorem drawBox_realizes (h : a+22 ≤ digits n) :
    (drawBox b c h).Realizes (countLower b c (.draw : Call (Fin n) (a+2))) :=
  (issueStep_realizes b c (.draw : Op b c (a+2))).wrap _ _

end PathPrinting.Forest.Arbor
