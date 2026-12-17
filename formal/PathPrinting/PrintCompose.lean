module

public import PathPrinting.PrintCode

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Script
open Paid SimpleGraph

variable {V I : Type}

abbrev Maker (V I : Type) := SimpleGraph V → Fetch V I → V → V → Script V I
abbrev Loader (V I : Type) := Fetch V I → Script V I

/-- Runner initialization is independent of the supplied fetch. The
writer receives its filtered fetch once, at the entry to the script. -/
def load (read : Fetch V I) : Scribe (Arrow V I) (Loader V I) :=
  fun f => (step (f read)).send fun
    | .inl b => .inl b
    | .inr (a,p) => .inr (a,fun _ => p)

theorem load_run (read : Fetch V I) (k : ℕ) (f : Loader V I) :
    (load read).run k f = step.run k (f read) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Scribe.run,Scribe.run,load,seq_send]
    congr 1
    funext z
    rcases z with b|⟨a,p⟩
    · rfl
    · exact congrArg (fun r : Paid (Result V I) => r.send (Scribe.append a)) (ih (fun _ => p))

def runner (F : Maker V I) (n fee : ℕ) : Runner V I (Loader V I) where
  writer _ read := (load read).surcharge 1
  start D x y read := F D read x y
  fuel := n
  fee := fee

theorem runner_run (F : Maker V I) (n fee : ℕ) (D : SimpleGraph V) (read : Fetch V I) (x y : V)
    (hf : (F D read x y).Fits n) :
    let r := runner F n fee
    (r.writer D read).run r.fuel (r.start D x y) =
      (F D read x y).eval.map (fun z => (z.1,z.2+z.1.2.length)) := by
  simp only [runner,Scribe.surcharge_run,load_run,hf.run,mul_one]

/-- On success, the proof projection concatenates two child streams.
Failure of the first skips the write and the right child. -/
theorem eval_join (p q : Script V I) (a : Arrow V I) :
    (p.pipe (.put a q)).eval =
      p.eval.seq (fun l => if l.1 then q.eval.send (joined a l) else ret l) := by
  rw [eval_pipe,eval]
  congr 1
  funext l
  rcases l with ⟨_|_,xs⟩ <;> simp [thenRun,Scribe.append,send_send]
  congr 1

end PathPrinting.Electrical.Script
