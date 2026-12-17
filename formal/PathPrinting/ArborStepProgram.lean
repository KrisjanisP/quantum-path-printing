module

public import PathPrinting.ArborOuterStep
public import PathPrinting.ArborCallStep
public import PathPrinting.ArborDirectStation

@[expose] public section
namespace PathPrinting.Forest.Arbor
open Dialogue Scribe

variable {n a : ℕ} (b : Setup (Fin n)) (ha : a+22 ≤ digits n)
  (decode : ∀ i : Call (Fin n) (a+2), Parcel n (a+2) → Reply i)

def deskStep (T : ℕ) (x : Desk (Fin n) T (a+2)) :
    OfficeStep decode (Tick (Fin n) (Desk (Fin n) T (a+2))) :=
  relayStep decode (outer_spans (a := a+2) ha).1 b T (stepStart b T _)
    (fun z => passStep b ha decode T z (memory (population n) (a+5))
      (counterCap (population n) T)) x

theorem deskStep_realizes (T : ℕ) (x : Desk (Fin n) T (a+2)) :
    (deskStep b ha decode T x).Realizes
      ((uniformDecoder decode).project ((relay b T (a+2)).step x)) :=
  relayStep_realizes decode _ b T _ _ x (stepStart_eq b T (a+2))
    (fun z wr r => passStep_realizes b ha decode T z _ _ wr r)

def programStep : StreamState (Fin n) a →
    OfficeStep decode (Tick (Fin n) (StreamState (Fin n) a))
  | none =>
    ((askStep decode .scale).map fun v =>
      let N := population n
      let i := clamp N (Fintype.card_pos_iff.mpr ⟨b.s⟩) v
      let k := attempts N (a+2)
      .inr (none,some ⟨i,(counter k k,none)⟩)).wrap (Pocket.word _).opt
        (by have := (outer_spans (a := a+2) ha).1; omega)
  | some ⟨i,x⟩ => (deskStep b ha decode i.val x).map (liftTick fun y => some ⟨i,y⟩)

theorem programStep_realizes (x : StreamState (Fin n) a) :
    (programStep b ha decode x).Realizes ((uniformDecoder decode).project (program b a x)) := by
  rcases x with _ | ⟨i,x⟩
  · rw [programStep,program,Decoder.project_post]
    exact ((askStep_realizes decode .scale).map _).wrap _ _
  · rw [programStep,program,Decoder.project_post]
    exact (deskStep_realizes b ha decode i.val x).map _

abbrev DriverToken (n a : ℕ) :=
  Stepper.Nested (OuterToken n (a+2)) Unit (Parcel n (a+2))

variable (c : Fin n → ℕ) (mass : ℕ) (hm : mass = ∑ v, c v)

/-- A fixed-size caller token and one component register. A component
returns its own terminal word; decoding it neither enumerates possible
answers nor inspects any execution history. -/
def directCode : TurnCode b c a (DriverToken n a) :=
  let f := callStep b c mass hm ha
  let d := Stepper.terminals (q := alphabet (Fin n) (a+2)) f nullReply
  fun x => Stepper.dispatch (q := alphabet (Fin n) (a+2)) f nullReply
    (programStep b ha d.cast x) (.reserve 0)

theorem directCode_correct : (directCode b ha c mass hm).Correct := by
  intro x
  let f := callStep b c mass hm ha
  let d := Stepper.terminals (q := alphabet (Fin n) (a+2)) f nullReply
  exact Stepper.Realizes.dispatch (q := alphabet (Fin n) (a+2))
    (r := runPanel b c (a+2)) (f := f) (fallback := nullReply)
    (p := programStep b ha d.cast x) (.reserve 0) (read := countLower b c)
    (programStep_realizes b ha d.cast x) (program_ok b a x)
    (callStep_realizes b c mass hm ha) (fun i _ => countLower_starts b c i)

end PathPrinting.Forest.Arbor
