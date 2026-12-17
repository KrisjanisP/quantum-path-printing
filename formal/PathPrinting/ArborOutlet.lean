module

public import PathPrinting.ArborSegment
public import PathPrinting.ArborVotes

@[expose] public section
namespace PathPrinting.Dialogue
variable {Ω Ψ A S T : Type} {q : Menu Ω} {r : Menu Ψ}

namespace Stepper

/-- At a component exit return the terminal token itself. A caller
can inspect this token to recover the result without a label table. -/
def outlet (p : Stepper r A T) : Stepper r T T :=
  ⟨p.start,fun z => match p.step z with
    | .halt _ => .halt z
    | .ask i next => .ask i next⟩

def recover (p : Stepper r A T) (fallback : A) (z : T) : A :=
  match p.step z with
  | .halt x => x
  | .ask _ _ => fallback

variable (f : ∀ i, Stepper r (q.Answer i) T) (fallback : ∀ i, q.Answer i)

def terminals : Decoder q where
  Code _ := T
  cast i := (f i).recover (fallback i)

theorem terminals_cast (i : q.Index) (z : T) (x : q.Answer i)
    (h : (f i).step z = .halt x) : (terminals f fallback).cast i z = x := by
  simp only [terminals,recover,h]

variable (p : Stepper (terminals f fallback).menu A S) (idle : r.Index)

def dispatch : Stepper r A (Nested S Unit T) :=
  p.replace (fun i => (f i).outlet) idle

variable {p f fallback} {read : ∀ i, Dialogue r (q.Answer i)}
  {P : q.Index → Prop} {t : Dialogue q A}

private theorem dispatch_entry {s : S} {i : q.Index} {next : T → S}
    (hs : p.step s = .ask i next)
    {v : Dialogue r (q.Answer i)} (hv : (f i).Realizes v) (hp : Starts v) :
    let run := (dispatch f fallback p idle).step
    run (s,(),none) = run (s,(),some (some (f i).start)) := by
  have hg : Tracks (f i).step (f i).start v := hv
  cases hg with
  | halt => exact False.elim hp
  | ask h _ =>
    simp only [dispatch,replace,nest,enterAt,hs,outlet,h,Option.getD_some]

/-- The projected outer code may see arbitrary terminal tokens.
Only honest exits are sent, including after impossible micro-replies.
No finiteness assumption is made on the component answer type. -/
theorem Realizes.dispatch (h : p.Realizes ((terminals f fallback).project t))
    (ht : t.Uses P) (hf : ∀ i, P i → (f i).Realizes (read i))
    (hp : ∀ i, P i → Starts (read i)) :
    (dispatch f fallback p idle).Realizes (t.replaceCalls read) := by
  let d := terminals f fallback
  let run := (Stepper.dispatch f fallback p idle).step
  suffices ∀ (v : Dialogue q A) s, Tracks p.step s (d.project v) → v.Uses P →
      Tracks run (s,(),none) (v.replaceCalls read) from this t p.start h ht
  intro v
  induction v with
  | stop a =>
    intro s hs _
    rw [Decoder.project] at hs
    cases hs with
    | halt hz =>
      exact .halt (by simp only [run,Stepper.dispatch,Stepper.replace,Stepper.nest,enterAt,hz])
  | ask i k ih =>
    intro s hs hu
    rw [Decoder.project] at hs
    cases hs with
    | @ask _ _ _ next hz hn =>
      rw [replaceCalls]
      apply Tracks.same _ (dispatch_entry idle hz (hf i hu.1) (hp i hu.1))
      apply Tracks.splice (hf i hu.1) (fun z => (s,(),some (some z)))
      · intro z j m hm
        simp only [Stepper.dispatch,Stepper.replace,Stepper.nest,hz,Option.getD_some,outlet,hm]
      · intro z x hx
        have he : d.cast i z = x := terminals_cast f fallback i z x hx
        have hn' := hn z
        change Tracks p.step (next z) (d.project (k (d.cast i z))) at hn'
        rw [he] at hn'
        apply (ih x _ hn' (hu.2 x)).same
        simp only [run,Stepper.dispatch,Stepper.replace,Stepper.nest,hz,Option.getD_some,outlet,hx]

end Stepper
end PathPrinting.Dialogue
