module

public import PathPrinting.ArborStepGuard
public import PathPrinting.ArborStepRelay
public import PathPrinting.ArborStepMark
public import PathPrinting.ArborParcel

@[expose] public section
namespace PathPrinting.Dialogue.Decoder

theorem project_post {Ω X Y : Type} {q : Menu Ω} (d : Decoder q)
    (t : Dialogue q X) (f : X → Y) : d.project (t.post f) = (d.project t).post f := by
  rw [Dialogue.post,d.project_bind]
  rfl

end PathPrinting.Dialogue.Decoder

namespace PathPrinting.Dialogue.Stepper

theorem Realizes.map_eq {Ω X Y S : Type} {q : Menu Ω} {p : Stepper q X S}
    {t : Dialogue q X} {f g : X → Y} (h : p.Realizes t) (he : ∀ x, f x = g x) :
    (p.map f).Realizes (t.post g) := by
  rw [funext he]
  exact h.map _

end PathPrinting.Dialogue.Stepper

namespace PathPrinting.Forest.Arbor
open Dialogue CutPlan Scribe

abbrev outerWidth (n a : ℕ) := officeWidth a (replyWidth a) * digits n
abbrev OuterToken (n a : ℕ) := Fin (outerWidth n a) → Bool

variable {n a : ℕ} (b : Setup (Fin n)) (ha : a+20 ≤ digits n)

theorem outer_spans (ha : a+20 ≤ digits n) :
    let w := parcelWidth n a
    (1+w)+(1+(1+w)) ≤ outerWidth n a ∧ acrossSpan w ≤ outerWidth n a := by
  have hr := acrossSpan_le (parcelWidth n a)
  simp only [outerWidth,officeWidth,parcelWidth,Nat.add_mul,Nat.mul_assoc,one_mul] at hr ⊢
  omega

include b in
theorem down_span (ha : a+20 ≤ digits n) :
    downSpan n a (parcelWidth n a) ≤ outerWidth n a := by
  refine (downSpan_le n a (parcelWidth n a) b.s ha).trans ?_
  simp only [outerWidth,officeWidth,parcelWidth,digits,population,Nat.add_mul,Nat.mul_assoc,one_mul]
  omega

variable (decode : ∀ i : Call (Fin n) a, Parcel n a → Reply i)
  (T : ℕ) (z : Symbol (Fin n) a)

abbrev OfficeStep {n a : ℕ} (decode : ∀ i : Call (Fin n) a, Parcel n a → Reply i)
    (A : Type) := Stepper (uniformDecoder decode).menu A (OuterToken n a)

/-- Descending and crossing are disjoint branches. The desk determines
which decoding of the same words to use, including on malformed desks. -/
def moveStep : Raw b.s T a → OfficeStep decode (Move b.s T a)
  | ⟨.enter,s,A,x⟩ =>
    let j := baseLog (population n)
    let m := (startLog (population n) (a+3) T+j-1)/j
    if s.length = m then Stepper.done (fun _ => false) (some (⟨.back,s,A,x⟩,[]))
    else if s.length < m then
      (downStep decode b T z s A x (stepBlock b)).wrap
        (downPocket n a b.s ha (Pocket.word _)) (down_span b ha)
    else Stepper.done (fun _ => false) none
  | ⟨.back,[],_,_⟩ | ⟨.back,⟨0,_⟩ :: _,_,_⟩ => Stepper.done (fun _ => false) none
  | ⟨.back,⟨1,_⟩ :: s,A,x⟩ =>
    let A' := fun j => if A j ≤ s.length then A j else 0
    Stepper.done (fun _ => false) (some (⟨.back,s,A',x⟩,[]))
  | ⟨.back,⟨k+2,d⟩ :: s,A,x⟩ =>
    (acrossStep decode b T z s A x k d).wrap (acrossPocket (Pocket.word _)) (outer_spans ha).2

theorem moveStep_realizes (u : Raw b.s T a) :
    (moveStep b ha decode T z u).Realizes ((uniformDecoder decode).project (move b T z u)) := by
  rcases u with ⟨phase,s,A,x⟩
  cases phase with
  | enter =>
    let j := baseLog (population n)
    let m := (startLog (population n) (a+3) T+j-1)/j
    have he : (shape b.s T a).m = m := rfl
    simp only [moveStep,move,he]
    split
    · exact Stepper.done_realizes _ _
    split
    · exact (downStep_realizes decode b T z s A x (stepBlock b)
        (by funext t p d i e; exact stepBlock_eq b t p d i e)).wrap _ _
    · exact Stepper.done_realizes _ _
  | back =>
    rcases s with _ | ⟨⟨_ | _ | k,d⟩,s⟩
    · exact Stepper.done_realizes _ _
    · exact Stepper.done_realizes _ _
    · exact Stepper.done_realizes _ _
    · exact (acrossStep_realizes decode b T z s A x k d).wrap _ _

def passStep (lim : Limits) (B : ℕ) (wr : Bool) (r : Store (Fin n) lim B) :
    OfficeStep decode (Tick (Fin n) (Store (Fin n) lim B)) :=
  match stepUnpack b T a lim B r with
  | none => Stepper.done (fun _ => false) (.inl false)
  | some (u,i) =>
    let j := i+stepCharge b T a u
    if j ≤ B then (moveStep b ha decode T z u).map (stepGuard b T a lim B wr j)
    else Stepper.done (fun _ => false) (.inl false)

theorem passStep_realizes (lim : Limits) (B : ℕ) (wr : Bool) (r : Store (Fin n) lim B) :
    (passStep b ha decode T z lim B wr r).Realizes
      ((uniformDecoder decode).project (tick b T z lim B wr r)) := by
  rw [passStep,tick,stepUnpack_eq]
  cases unpack (shape b.s T a) (names (Fin n)) (tags (Fin n) a) r with
  | none => exact Stepper.done_realizes _ _
  | some p =>
    obtain ⟨u,i⟩ := p
    simp only [stepCharge_eq]
    split
    · rw [Decoder.project_post]
      refine (moveStep_realizes b ha decode T z u).map_eq ?_
      rintro (_|⟨y,out⟩) <;> simp only [stepGuard,stepStore_eq]
    · exact Stepper.done_realizes _ _

end PathPrinting.Forest.Arbor
