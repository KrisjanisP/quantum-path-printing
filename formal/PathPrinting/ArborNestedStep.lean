module

public import PathPrinting.ArborCascade
public import PathPrinting.ArborPadding
public import PathPrinting.ArborSplice

@[expose] public section
namespace PathPrinting.Dialogue

variable {Ω Ψ A S T U : Type} {q : Menu Ω} {r : Menu Ψ}

/-- Every component starts with at least one request. -/
def Starts : Dialogue q A → Prop
  | .stop _ => False
  | .ask _ _ => True

/-- Replace calls while retaining one public accumulator. At a terminal
label the machine can emit one final reservation before returning. -/
def chain (read : ∀ i, Dialogue r (q.Answer i))
    (update : U → ∀ i, q.Answer i → U) (bill : U → A → Option r.Index) :
    Dialogue q A → U → Dialogue r A
  | .stop a, u => match bill u a with
    | none => .stop a
    | some j => .ask j (fun _ => .stop a)
  | .ask i k, u => (read i).bind fun x => chain read update bill (k x) (update u i x)

namespace Stepper

/-- No call stack: the higher-level token determines the current
question again. The two tags distinguish entry and final payment
from a suspended subroutine. -/
abbrev Nested (S U T : Type) := S × U × Option (Option T)

variable (p : Stepper q A S) (f : ∀ i, Stepper r (q.Answer i) T)
  (update : U → ∀ i, q.Answer i → U) (bill : U → A → Option r.Index)
  (idle : r.Index)

def enterAt (s : S) (u : U) : Instruction r A (Nested S U T) :=
  match p.step s with
  | .halt a => match bill u a with
    | none => .halt a
    | some j => .ask j (fun _ => (s,u,some none))
  | .ask i _ => match (f i).step (f i).start with
    | .ask j next => .ask j (fun x => (s,u,some (some (next x))))
    | .halt _ => .ask idle (fun _ => (s,u,none))

def nest (initial : U) : Stepper r A (Nested S U T) :=
  ⟨(p.start,initial,none),fun z =>
    let s := z.1
    let u := z.2.1
    match z.2.2 with
    | none => enterAt p f bill idle s u
    | some t => match p.step s with
      | .halt a => .halt a
      | .ask i next => match (f i).step (t.getD (f i).start) with
        | .ask j k => .ask j (fun x => (s,u,some (some (k x))))
        | .halt x => enterAt p f bill idle (next x) (update u i x)⟩

variable {p f} {read : ∀ i, Dialogue r (q.Answer i)} (initial : U)

private theorem enter_eq {s i} {next : q.Answer i → S}
    {v : Dialogue r (q.Answer i)} (hf : (f i).Realizes v) (hp : Starts v)
    (hs : p.step s = .ask i next) (u : U) :
    let run := (p.nest f update bill idle initial).step
    run (s,u,none) = run (s,u,some (some (f i).start)) := by
  have h : ∃ j k, (f i).step (f i).start = .ask j k := by
    have ht : Tracks (f i).step (f i).start v := hf
    cases ht with
    | halt => exact False.elim hp
    | ask h _ => exact ⟨_,_,h⟩
  obtain ⟨j,k,h⟩ := h
  simp only [nest,enterAt,hs,h,Option.getD_some]

theorem Realizes.nestOn {t : Dialogue q A} (h : p.Realizes t)
    {P : q.Index → Prop} (ht : t.Uses P) (hf : ∀ i, P i → (f i).Realizes (read i))
    (hp : ∀ i, P i → Starts (read i)) :
    (p.nest f update bill idle initial).Realizes (chain read update bill t initial) := by
  let run := (p.nest f update bill idle initial).step
  suffices ∀ s (v : Dialogue q A), Tracks p.step s v →
      v.Uses P → ∀ u, Tracks run (s,u,none) (chain read update bill v u) from this _ _ h ht _
  intro s v hv
  induction hv with
  | @halt s a hs =>
    intro _ u
    rw [chain]
    cases hb : bill u a with
    | none => exact .halt (by simp only [run,Stepper.nest,enterAt,hs,hb])
    | some j =>
      refine .ask (next := fun _ => (s,u,some none)) ?_ (fun _ => .halt ?_)
      · simp only [run,Stepper.nest,enterAt,hs,hb]
      · simp only [run,Stepper.nest,hs]
  | @ask s i k next hs _ ih =>
    intro hu u
    rw [chain]
    apply Tracks.same _ (enter_eq update bill idle initial (hf i hu.1) (hp i hu.1) hs u)
    apply Tracks.splice (hf i hu.1) (fun z => (s,u,some (some z)))
    · intro z j m hz
      simp only [Stepper.nest,hs,Option.getD_some,hz]
    · intro z x hz
      apply (ih x (hu.2 x) (update u i x)).same
      simp only [run,Stepper.nest,hs,Option.getD_some,hz]

theorem Realizes.nest {t : Dialogue q A} (h : p.Realizes t)
    (hf : ∀ i, (f i).Realizes (read i)) (hp : ∀ i, Starts (read i)) :
    (p.nest f update bill idle initial).Realizes (chain read update bill t initial) :=
  h.nestOn update bill idle initial (uses_true _) (fun i _ => hf i) (fun i _ => hp i)

end Stepper
end PathPrinting.Dialogue
