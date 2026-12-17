module

public import PathPrinting.ArborPipe
public import PathPrinting.ArborTrim
public import PathPrinting.WritePrefix

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor

variable {V : Type} [Fintype V] (b : Setup V) (c : V → ℕ) (a : ℕ)

abbrev Turn (V : Type) [Fintype V] (a : ℕ) := Option (Tick V (StreamState V a))

/-- This is the entire code of one turn, with the remaining budget supplied
before any measurements. The state contains no output or transcript. -/
def schedule (x : StreamState V a) (m : ℕ) : Micro b c (a+2) (Turn V a) :=
  trim (driver b c a x) m

theorem schedule_fits (x : StreamState V a) (m : ℕ) :
    Fits (schedule b c a x m) m := trim_fits _ _

variable (f : ∀ i : Op b c (a+2), Paid (Output i))

/-- An observer. It records a write only at the end of a completed turn.
In particular, `none` returns the full charge but contributes no write. -/
def execute : ℕ → StreamState V a → ℕ → Paid (Option Bool × List V)
  | 0, _, _ => Paid.ret (some false,[])
  | k+1, x, m =>
      ((schedule b c a x m).serve f).bind fun z =>
        match z.1 with
        | none => PMF.pure ((none,[]),m)
        | some (.inl h) => PMF.pure ((some h,[]),z.2)
        | some (.inr (v,y)) =>
          (execute k y (m-z.2)).map (fun w => (Scribe.keep v w.1,z.2+w.2))

def start (K M : ℕ) : Paid (Option Bool × List V) :=
  execute b c a f (streamFuel (Fintype.card V)) none (powerCutoff (Fintype.card V) K M)

variable (G : SimpleGraph V)

theorem schedule_eq (x : StreamState V a) (m : ℕ) :
    (schedule b c a x m).serve (pay G) = (run b a G c x).timeout m := by
  rw [schedule,trim_eq,driver_eq]

theorem execute_eq (k : ℕ) (x : StreamState V a) (m : ℕ) :
    execute b c a (pay G) k x m = (run b a G c).limited k x m := by
  induction k generalizing x m with
  | zero => rfl
  | succ k ih =>
    simp only [execute,schedule_eq,Scribe.limited,ih]
    congr 1
    funext z
    rcases z with ⟨_ | (_ | ⟨v,y⟩),i⟩ <;> rfl

theorem start_eq (K M : ℕ) : start b c a (pay G) K M = law b a G c K M :=
  execute_eq _ _ _ _ _ _ _

/-- A faulty run may write an incorrect prefix. Timeout is exactly the
over-budget case of the original uncapped run, retaining the earlier writes. -/
theorem timed_prefix (k : ℕ) (x : StreamState V a) (m : ℕ)
    (w : (Option Bool × List V) × ℕ) (hw : w ∈ (execute b c a (pay G) k x m).support) :
    ∃ z ∈ ((run b a G c).run k x).support, w.1.2 <+: z.1.2 ∧
      (if z.2 ≤ m then w = ((some z.1.1,z.1.2),z.2)
       else w.1.1 = none ∧ w.2 = m) := by
  rw [execute_eq] at hw
  exact Scribe.limited_prefix _ _ _ _ _ hw

end PathPrinting.Forest.Arbor
