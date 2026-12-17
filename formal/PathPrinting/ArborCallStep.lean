module

public import PathPrinting.ArborSearchStep
public import PathPrinting.ArborCallEntry
public import PathPrinting.ArborOutlet

@[expose] public section
namespace PathPrinting.Forest.Arbor
open Dialogue

variable {n a : ℕ} (b : Setup (Fin n)) (c : Fin n → ℕ)
  (ha : a+20 ≤ digits n) (u : Site (Fin n) a) (hu : SizeOK (Fin n) u.T)
  (Q : Search (⊤ : SimpleGraph (Fin n))) (h : Q = base b c u)

def lookupBox (v : Label (Fin n) a) : ConsoleStep b c a (Option ℕ) (Parcel n a) :=
  let r := numericNames (population n)
  let t := labelCount 1 Q.K r ((population n)^(a+128))
  have hw := searchWindow b c u none Q h ha hu
  have hc := siteCaps Q hw ha
  (lookupStep b c u Q h t v).wrap
    (lookupPocket Q r t (digits n) hc.2.2.2.2.2.2.2.1 hc.1 hc.2.2.2.1)
    ((lookupSpan_le hw.large).trans (small_parcel n a))

theorem lookupBox_realizes (v : Label (Fin n) a) :
    (lookupBox b c ha u hu Q h v).Realizes (countLower b c (.read u v)) := by
  subst Q
  exact (lookupStep_realizes b c u _ rfl _ v).wrap _ _

def tagBox (x y : Fin n) (U B : ℕ) :
    ConsoleStep b c a (Option (Label (Fin n) a)) (Parcel n a) :=
  let r := numericNames (population n)
  let L := numericTags (population n) a
  let t := tagCount L Q.K r ((population n)^(a+128))
  have hw := searchWindow b c u none Q h ha hu
  have hc := siteCaps Q hw ha
  (tagStep b c u Q h t x y U B).wrap
    (tagPocket Q r L t (digits n) hc.2.2.2.2.2.2.2.2 hc.1 hc.2.2.2.1 hc.2.2.2.2.1)
    ((tagSpan_le hw.large).trans (small_parcel n a))

theorem tagBox_realizes (x y : Fin n) (U B : ℕ) :
    (tagBox b c ha u hu Q h x y U B).Realizes (countLower b c (.tag u x y U B)) := by
  subst Q
  exact (tagStep_realizes b c u _ rfl _ x y U B).wrap _ _

def checkSize (n T : ℕ) : Decidable (SizeOK (Fin n) T) :=
  if h : T ≤ 8*population n ∧ T = 2^Nat.log 2 T then isTrue ⟨h.1,_,h.2⟩
  else isFalse fun ⟨ht,i,hi⟩ => h ⟨ht,by rw [hi,Nat.log_pow (by decide : 1 < 2)]⟩

def checkCall : ∀ i : Call (Fin n) a, Decidable (callOK i)
  | .scale | .draw => isTrue trivial
  | .root T _ => checkSize n T
  | .edge u .. | .estimate u | .read u _ | .tag u .. => checkSize n u.T

def nullReply : ∀ i : Call (Fin n) (a+2), Reply i
  | .scale | .estimate _ => 0
  | .draw => (pairDigits (population n) a).symm (fun _ => false)
  | .root .. => false
  | .edge .. | .read .. | .tag .. => none

variable (mass : ℕ) (hm : mass = ∑ v, c v)

def estimateValue (R : Search (⊤ : SimpleGraph (Fin n))) (z : R.ScanResult) : ℕ :=
  (z.map fun v => R.upper v.1).getD 0

def legalStep (hl : a+22 ≤ digits n) :
    ∀ i : Call (Fin n) (a+2), callOK i → ConsoleStep b c (a+2) (Reply i) (Parcel n (a+2))
  | .scale, _ => scaleBox b c hl
  | .draw, _ => drawBox b c hl
  | .root T z, _ => rootBox b c hl T z
  | .edge s d x y, hs =>
      scanBox b c hl s hs (some d) x y (fun _ z => z.bind Prod.snd) mass hm
  | .estimate s, hs =>
      scanBox (A := ℕ) b c hl s hs none s.x s.x estimateValue mass hm
  | .read s v, hs => lookupBox b c hl s hs _ (deviceStep_eq b c s mass hm _) v
  | .tag s x y U B, hs => tagBox b c hl s hs _ (deviceStep_eq b c s mass hm _) x y U B

set_option maxHeartbeats 600000 in
theorem legalStep_realizes (hl : a+22 ≤ digits n) (i : Call (Fin n) (a+2)) (hi : callOK i) :
    (legalStep b c mass hm hl i hi).Realizes (countLower b c i) := by
  cases i with
  | scale => exact scaleBox_realizes b c hl
  | draw => exact drawBox_realizes b c hl
  | root T z => exact rootBox_realizes b c hl T z
  | edge s d x y =>
    exact scanBox_realizes b c hl s hi (some d) x y (fun _ z => z.bind Prod.snd) mass hm
  | estimate s =>
    rw [legalStep,countLower]
    exact scanBox_realizes (A := ℕ) b c hl s hi none s.x s.x estimateValue mass hm
  | read s v => exact lookupBox_realizes b c hl s hi _ (deviceStep_eq b c s mass hm _) v
  | tag s x y U B => exact tagBox_realizes b c hl s hi _ (deviceStep_eq b c s mass hm _) x y U B

/-- Every request type has the same register width. The default on
ill-sized sites makes this a total transition even on arbitrary words. -/
def callStep (hl : a+22 ≤ digits n) (i : Call (Fin n) (a+2)) :
    ConsoleStep b c (a+2) (Reply i) (Parcel n (a+2)) :=
  letI := checkCall i
  if h : callOK i then legalStep b c mass hm hl i h
  else Stepper.done (fun _ => false) (nullReply i)

theorem callStep_realizes (hl : a+22 ≤ digits n) (i : Call (Fin n) (a+2)) (hi : callOK i) :
    (callStep b c mass hm hl i).Realizes (countLower b c i) := by
  rw [callStep,dite_eq_left hi]
  exact legalStep_realizes b c mass hm hl i hi

end PathPrinting.Forest.Arbor
