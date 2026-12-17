module

public import PathPrinting.SharedProgram
public import PathPrinting.RaceFrame

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Paid SimpleGraph GraphFlow

def nextJob {P : Inventory} {d k : ℕ} {A : Type}
    {cmp : A → A → Paid A} (duel : ∀ x y, Job P d k 2 (cmp x y))
    (s t : Option A) : Job P d k 2 (playNext cmp s t) := by
  cases s with
  | none => exact Job.pure t
  | some x =>
    cases t with
    | none => exact Job.pure (some x)
    | some y => exact (duel x y).map some

/-- Pass exactly the number of trials still to come to each duel. -/
def countedJob {P : Inventory} {d k a limit : ℕ} {A : Type}
    {cmp : A → A → Paid A} {p : Paid (Option A)}
    (entry : Job P d k a p) (duel : Fin limit → ∀ x y, Job P d k 2 (cmp x y))
    (n : ℕ) (hn : n ≤ limit) (s : Option A) :
    Job P d k (n*(a+2)) (playFresh cmp p n s) := by
  induction n generalizing s with
  | zero => exact Job.pure s
  | succ n ih =>
    exact ((entry.seq fun v => (nextJob (duel ⟨n,hn⟩) s v).seq fun t => ih (by omega) t).cast (by
      simp only [Nat.succ_mul]
      omega)).same rfl

def raceJob {P : Inventory} {d k a : ℕ} {A : Type}
    {cmp : A → A → Paid A} {p : Paid (Option A)}
    (entry : Job P d k a p) (duel : ∀ x y, Job P d k 2 (cmp x y))
    (n : ℕ) (s : Option A) : Job P d k (n*(a+2)) (playFresh cmp p n s) :=
  countedJob entry (fun _ => duel) n le_rfl s

namespace Race
variable {P : Inventory} {d k n : ℕ} {V I : Type} [Fintype V]
  {D : SimpleGraph V} {call : Backup D} (hf : FitsCall n call)

/-- The phase supplies the first return, including failure, on the second descent. -/
abbrev Child (P : Inventory) (d k n : ℕ) (I : Type) (call : Backup D) :=
  ∀ (z : Pair D I) (phase : Option (Stub n)),
    Job P d k 1 (call (read z.1).1.1 (read z.2).1.1 (edge z phase))

def compareJob (r : Child P d k n I call) (z : Pair D I) : Job P d k 2 (compare n call z) :=
  ((r z none).map (Stub.save n)).seq fun s =>
    ((r z (some s)).map (Stub.save n)).map (decidePair z s)

def badgeJob (r : Child P d k n I call) (a b : Card D I) : Job P d k 2 (duel call a b) :=
  ((compareJob r (save (read a),save (read b))).same
    (compare_eq hf (read a) (read b))).map save

variable {m : ℕ} (r : Fin m → Child P d k n I call)

/-- Every incumbent is a pair of endpoints with one sign and one slot.
Both returns are reduced to bounded stubs before the comparison. -/
def storedJob {a : ℕ} {p : Paid (Option (Badged D I))} (entry : Job P d k a p) :
    Job P d k (m*(a+2)) (playFresh (badgeDuel call) p m none) :=
  ((countedJob (entry.map (Option.map save)) (fun j => badgeJob hf (r j)) m le_rfl none).map
    (Option.map read)).same
    (play_eq call p m)

include hf r in
theorem stored_law {a : ℕ} {p : Paid (Option (Badged D I))} (entry : Job P d k a p) :
    (storedJob hf r entry).code.flat.law =
      (playFresh (badgeDuel call) p m none).map (fun z => (z.1,m*(a+2)+k*z.2)) :=
  (storedJob hf r entry).correct

end Race

theorem race_law {P : Inventory} {d k a : ℕ} {A : Type}
    {cmp : A → A → Paid A} {p : Paid (Option A)}
    (entry : Job P d k a p) (duel : ∀ x y, Job P d k 2 (cmp x y))
    (n : ℕ) (s : Option A) :
    (raceJob entry duel n s).code.flat.law =
      (playFresh cmp p n s).map (fun z => (z.1, n*(a+2)+k*z.2)) :=
  (raceJob entry duel n s).correct

end PathPrinting.Electrical
