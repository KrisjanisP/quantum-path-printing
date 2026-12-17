module

public import PathPrinting.ArborResume
public import PathPrinting.ArborPlan

@[expose] public section
namespace PathPrinting.Dialogue

/-- Local code for one turn. Only `S` crosses a reply boundary. -/
structure Stepper {Ω : Type} (q : Menu Ω) (A S : Type) where
  start : S
  step : S → Instruction q A S

variable {Ω A B S T : Type} {q : Menu Ω}

/-- The residual dialogue is proof data. Every answer, even one of
probability zero, has to lead to the corresponding continuation. -/
inductive Tracks (step : S → Instruction q A S) : S → Dialogue q A → Prop where
  | halt {s a} (h : step s = .halt a) : Tracks step s (.stop a)
  | ask {s i} {k : q.Answer i → Dialogue q A} {next : q.Answer i → S}
      (h : step s = .ask i next) (hnext : ∀ x, Tracks step (next x) (k x)) :
      Tracks step s (.ask i k)

def Stepper.Realizes (p : Stepper q A S) (t : Dialogue q A) := Tracks p.step p.start t

def Instruction.recode (f : S → T) : Instruction q A S → Instruction q A T
  | .halt a => .halt a
  | .ask i next => .ask i (fun x => f (next x))

variable {step : S → Instruction q A S} {s : S} {t : Dialogue q A}

theorem Tracks.recode {run : T → Instruction q A T} (h : Tracks step s t)
    (f : S → T) (he : ∀ z, run (f z) = (step z).recode f) : Tracks run (f s) t := by
  induction h with
  | halt h => exact .halt (by rw [he,h]; rfl)
  | ask h _ ih => exact .ask (by rw [he,h]; rfl) ih

def Stepper.store (p : Stepper q A S) (put : S → T) (get : T → S) : Stepper q A T :=
  ⟨put p.start,fun z => (p.step (get z)).recode put⟩

theorem Stepper.Realizes.store {p : Stepper q A S} (h : p.Realizes t)
    {put : S → T} {get : T → S} (he : Function.LeftInverse get put) :
    (p.store put get).Realizes t :=
  Tracks.recode h put (by intro z; simp only [Stepper.store, he z])

private theorem Tracks.compare {F : ∀ i, Finset (q.Answer i)} {U : Finset (Dialogue q A)}
    (h : Tracks step s t) (hf : ∀ i x, x ∈ F i) (hp : FitsPool F U t)
    (fallback : Dialogue q A) (fuel : ℕ) :
    Instruction.unroll step fallback fuel s =
      Instruction.unroll (poolStep hf) fallback fuel (⟨t,hp⟩ : PoolState F U) := by
  induction h generalizing fuel with
  | halt h =>
    cases fuel with
    | zero => rfl
    | succ n => rw [Instruction.unroll,h]; rfl
  | ask h _ ih =>
    cases fuel with
    | zero => rfl
    | succ n =>
      rw [Instruction.unroll,h]
      exact congrArg (Dialogue.ask _) (funext fun x => ih x (hp.2 x (hf _ x)) n)

/-- Reuse a seat estimate as a bound on observation fuel. Neither the
pool nor a choice of its enumeration occurs in the transition code. -/
theorem Tracks.unroll {F : ∀ i, Finset (q.Answer i)} {N : ℕ}
    (h : Tracks step s t) (hf : ∀ i x, x ∈ F i) (hp : FitsSize F t N)
    (fallback : Dialogue q A) :
    Instruction.unroll step fallback N s = t := by
  obtain ⟨U,hu,hp⟩ := hp
  exact (h.compare hf hp fallback N).trans (pool_unroll hf fallback ⟨t,hp⟩ hu)

namespace Stepper

def done (s : S) (a : A) : Stepper q A S := ⟨s,fun _ => .halt a⟩

theorem done_realizes (s : S) (a : A) : (done (q := q) s a).Realizes (.stop a) :=
  .halt rfl

def read (q : Menu Ω) (i : q.Index) : Stepper q (q.Answer i) (Option (q.Answer i)) :=
  ⟨none, fun z => match z with
    | none => .ask i some
    | some x => .halt x⟩

theorem read_realizes (q : Menu Ω) (i : q.Index) : (read q i).Realizes (request q i) :=
  .ask (next := some) rfl fun _ => .halt rfl

def map (p : Stepper q A S) (f : A → B) : Stepper q B S :=
  ⟨p.start,fun z => match p.step z with
    | .halt x => .halt (f x)
    | .ask i k => .ask i k⟩

theorem Realizes.map {p : Stepper q A S} (h : p.Realizes t) (f : A → B) :
    (p.map f).Realizes (t.post f) := by
  suffices ∀ z (v : Dialogue q A), Tracks p.step z v →
      Tracks (p.map f).step z (v.post f) from this _ _ h
  intro z v hv
  induction hv with
  | halt h => exact .halt (by simp only [Stepper.map,h])
  | ask h _ ih => exact .ask (by simp only [Stepper.map,h]) ih

end Stepper
end PathPrinting.Dialogue
