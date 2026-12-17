module

public import PathPrinting.ArborStepper
public import PathPrinting.FieldCodec

@[expose] public section
namespace PathPrinting.Dialogue
open Forest

variable {Ω A B S T : Type} {q : Menu Ω} {t : Dialogue q A} {k : A → Dialogue q B}

theorem Tracks.same {step : S → Instruction q A S} {s z : S}
    (h : Tracks step s t) (he : step z = step s) : Tracks step z t := by
  cases h with
  | halt h => exact .halt (he.trans h)
  | ask h hn => exact .ask (he.trans h) hn

/-- Substituting a subroutine only needs a simulation at suspensions
and a correct jump at each of its exits. -/
theorem Tracks.splice {step : S → Instruction q A S} {run : T → Instruction q B T}
    {s : S} (h : Tracks step s t) (f : S → T)
    (ask : ∀ z i (next : q.Answer i → S), step z = .ask i next →
      run (f z) = .ask i (fun x => f (next x)))
    (halt : ∀ z x, step z = .halt x → Tracks run (f z) (k x)) :
    Tracks run (f s) (t.bind k) := by
  induction h with
  | halt h => exact halt _ _ h
  | ask h _ ih => exact .ask (ask _ _ _ h) ih

namespace Stepper

/-- Keep the first machine's last token, not its result. Re-reading
that terminal instruction reconstructs the second machine's parameter
even when the intermediate result type is infinite. -/
def bind (p : Stepper q A S) (f : A → Stepper q B T) : Stepper q B (S × Option T) :=
  ⟨(p.start,none),fun z => match p.step z.1 with
    | .ask i next => .ask i fun x => (next x,none)
    | .halt x =>
      let v := f x
      (v.step (z.2.getD v.start)).recode (fun y => (z.1,some y))⟩

theorem Realizes.bind {p : Stepper q A S} {f : A → Stepper q B T}
    (h : p.Realizes t) (hf : ∀ a, (f a).Realizes (k a)) :
    (p.bind f).Realizes (t.bind k) := by
  refine Tracks.splice (run := (p.bind f).step) h (fun z => (z,none)) ?_ ?_
  · intro z i next hz
    simp only [Stepper.bind,hz]
  · intro z x hz
    have e (y : T) : (p.bind f).step (z,some y) =
        ((f x).step y).recode (fun u => (z,some u)) := by
      simp only [Stepper.bind,hz,Option.getD_some]
    have he : (p.bind f).step (z,none) = (p.bind f).step (z,some (f x).start) := by
      simp only [Stepper.bind,hz,Option.getD_none,Option.getD_some]
    have hv := Tracks.recode (run := (p.bind f).step) (hf x) (fun u => (z,some u)) e
    exact hv.same he

def pack {w : ℕ} (p : Stepper q A S) (c : FieldCodec S w) :
    Stepper q A (Fin w → Bool) := p.store c.put c.get

theorem Realizes.pack {p : Stepper q A S} (h : p.Realizes t) {w : ℕ} (c : FieldCodec S w) :
    (p.pack c).Realizes t := h.store c.get_put

/-- Changing the output on unused codes does not affect reachable tokens. -/
def pad {u w : ℕ} (p : Stepper q A (Fin u → Bool)) (h : u ≤ w) :
    Stepper q A (Fin w → Bool) :=
  p.store (fun y i => if hi : i.val < u then y ⟨i.val,hi⟩ else false)
    (fun y i => y (Fin.castLE h i))

theorem Realizes.pad {u w : ℕ} {p : Stepper q A (Fin u → Bool)}
    (h : p.Realizes t) (hw : u ≤ w) : (p.pad hw).Realizes t := by
  apply h.store
  intro y
  funext i
  simp

end Stepper
end PathPrinting.Dialogue
