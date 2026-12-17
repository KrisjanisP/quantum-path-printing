module

public import PathPrinting.TableRows
public import PathPrinting.TableWriter

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Table
open Paid PathPrinting.Balls.Stream

variable {V : Type} [LinearOrder V] {A R m : ℕ} {ask : Node V} {Q : Pricing}

def scanRate (A : ℕ) := mergeRate A + A*A

namespace Engine
variable (E : Engine Q ask)

/-- Replace the specification's min-plus join by the counted two-list
scan. Other table transitions do no grid search. -/
def combine : State V → Recipe Q (State V) × ℕ
  | .leave g (.right X Z Y l :: fs) =>
    let a := scored X Z Y l g
    (.stop (.leave a.1 fs),a.2)
  | s => (E.issue s,0)

theorem combine_law (s : State V) : (E.combine s).1.law = Table.step ask s := by
  cases s with
  | enter => exact E.issue_law _
  | leave g fs =>
    cases fs with
    | nil => rfl
    | cons f fs =>
      cases f with
      | left => rfl
      | right => simp only [combine,scored_eq,Recipe.law,Table.step]

theorem combine_bound {s : State V} (hs : Live A R m s) : (E.combine s).2 ≤ mergeRate A := by
  cases s with
  | enter => exact Nat.zero_le _
  | leave g fs =>
    obtain ⟨n,hg,hfs⟩ := hs
    cases hfs with
    | nil => exact Nat.zero_le _
    | left => exact Nat.zero_le _
    | right h hl => exact scored_bound h.1 h.2.1 h.2.2 hl.1 hg.1

def running (a : Desk V R m) (n : ℕ) (x y : V) (rest : Stack V) (s : State V) :
    Recipe Q (Tick V (Work V A R m)) × ℕ :=
  match output s with
  | some g =>
    let b := lookup x y g
    (.stop (.inr (none,idle A R m (replace n x y rest b.1))),b.2)
  | none =>
    let b := E.combine s
    (b.1.post (fun t => .inr (none,a,some (pack A R m t))),b.2)

theorem running_bound (a : Desk V R m) (n : ℕ) (x y : V) (rest : Stack V)
    {s : State V} (hs : Live A R m s) :
    (E.running (A := A) a n x y rest s).2 ≤ scanRate A := by
  rw [running]
  cases ho : output s with
  | none => exact (E.combine_bound hs).trans (Nat.le_add_right _ _)
  | some g =>
    have hg : g.length ≤ A*A := by
      cases s with
      | enter => contradiction
      | leave p fs =>
        cases fs with
        | cons => contradiction
        | nil =>
          obtain rfl : p = g := Option.some.inj ho
          obtain ⟨_,hg,_⟩ := hs
          exact hg.1
    exact ((lookup_eq x y g).2.trans hg).trans (Nat.le_add_left _ _)

/-- A cycle calls at most one node recipe. The integer observation
counts inspected table keys, candidate additions and comparisons, and
joined records stored. It is not a debit or an input to the writer. -/
def cycle (w : Work V A R m) : Recipe Q (Tick V (Work V A R m)) × ℕ :=
  match readDesk w.1 with
  | [] => (.stop (.inl true),0)
  | .write v :: rest => (.stop (.inr (some v,idle A R m rest)),0)
  | .call 0 _ _ :: rest => (.stop (.inr (none,idle A R m rest)),0)
  | .call (n+1) x y :: rest =>
    match w.2 with
    | none => (.stop (.inr (none,w.1,some (pack A R m (.enter m {x} {y} [])))),0)
    | some u => E.running w.1 n x y rest (unpack u)

theorem cycle_law (w : Work V A R m) : (E.cycle w).1.law = tick ask A R m w := by
  rw [cycle,tick]
  cases readDesk w.1 with
  | nil => rfl
  | cons c rest =>
    cases c with
    | write => rfl
    | call n x y =>
      cases n with
      | zero => rfl
      | succ n =>
        cases w.2 with
        | none => rfl
        | some u =>
          simp only [running]
          cases output (unpack u) with
          | some g => simp only [Recipe.law,(lookup_eq x y g).1]
          | none => simp only [Recipe.post_law,combine_law]

theorem cycle_bound (w : Work V A R m) : (E.cycle w).2 ≤ scanRate A := by
  rw [cycle]
  split
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · exact E.running_bound _ _ _ _ _ (unpack_live _)

end Engine
end PathPrinting.Balls.Table
