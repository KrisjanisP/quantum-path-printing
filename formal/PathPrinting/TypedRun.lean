module

public import PathPrinting.TypedRunner
public import PathPrinting.TimerPublic

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Spool
open Timer.Chip Bits SimpleGraph Ten

abbrev PlanMenu (P : Inventory) (V I : Type) (d : ℕ) :=
  Option (State V I d) → Blueprint P d (Tick V (Option (State V I d)))

variable {P : Inventory} {V I : Type} {d n w : ℕ} (c : Design n (w+1))
  (r : PlanMenu P V I d) (m : ℕ)

/-- Run the wired timer across ticks, retaining the operation behind each request. -/
def roll : ℕ → Store V I d → Memory n (w+1) → ℕ → QueueCode P ((Option Bool × List V) × ℕ)
  | 0, _, _, j => .stop ((some false,[]),j)
  | f+1, x, a, j =>
    (r (restore x)).wired c m a j fun z v i =>
      match z with
      | none => .stop ((none,[]),i)
      | some (.inl b) => .stop ((some b,[]),i)
      | some (.inr (y,s)) =>
        (roll f (pack s) v i).follow fun o => .stop (Scribe.keep y o.1,o.2)

theorem erase_roll (f : ℕ) (x : Store V I d) (a : Memory n (w+1)) (j : ℕ) :
    (roll c r m f x a j).erase = scroll c (fun s => (r s).erase) m f x a j := by
  induction f generalizing x a j with
  | zero => rfl
  | succ f ih =>
    rw [roll,scroll,Blueprint.erase_wired]
    apply congrArg ((r (restore x)).erase.wired c m a j)
    funext z v i
    rcases z with _ | (b|⟨y,s⟩)
    · rfl
    · rfl
    · simp only [QueueCode.erase_follow,ih,QueueCode.erase]

variable [Fintype V] [Fintype I] [DecidableEq V] {G : SimpleGraph V}
  {R : Rules} {g : ℕ} {β α : ℝ} (q : Circuits R n) (S : Socket G I) (c : V → ℕ)
  (h : Ten.Public R g n β α) (s t : V) (a : Fetch V I) (K : ℕ) (M : ℝ) (x : Scratch R n)

/-- Boot once and run the source jobs without erasing the request operands. -/
def typed : QueueCode (stock S c (box R n)) ((Option Bool × List V) × ℕ) :=
  let m := timer R g n K M
  let l := Timer.Chip.start (chipDepth R n) (830*size n) m
  roll q (fun u => (sourceJob S c h s t a u).plan) m
    (Script.fuel (2*(driver R g n).depth)+1) none (l.fire x) (l.cost x)

theorem typed_eq :
    totalWrites ((Mounted.observer S c).watch (typed q S c h s t a K M x).erase) =
      serial q S c h s t a K M x := by
  unfold typed serial wiredLog
  rw [erase_roll]
  rfl

end PathPrinting.Electrical.Spool
