module

public import PathPrinting.ArborStation
public import PathPrinting.ArborLedger

@[expose] public section
noncomputable section
namespace PathPrinting.Dialogue.Instruction
variable {Ω A S M : Type} [AddMonoid M] {q : Menu Ω}
  (step : S → Instruction q A S) (f : ∀ i, PMF (q.Answer i)) (fee : q.Index → M)
  (fallback : A)

/-- Run one instruction, then transfer just the new state. The recursion
index and return values belong to the observer, like the fee accumulator. -/
def collect : ℕ → S → Paid (A × M)
  | 0, _ => Paid.ret (fallback,0)
  | k+1, s => match step s with
    | .halt a => Paid.ret (a,0)
    | .ask i next => (ticket (f i) (q.price i)).seq fun x =>
        (collect k (next x)).send fun z => (z.1,fee i + z.2)

theorem collect_unroll (k : ℕ) (s : S) :
    collect step f fee fallback k s = logServe f fee (unroll step (.stop fallback) k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [collect,unroll]; cases step s <;> simp only [logServe,ih]

end PathPrinting.Dialogue.Instruction

namespace PathPrinting.Forest.Arbor.Station
variable {V M : Type} [Fintype V] [AddMonoid M] {a : ℕ} {b : Setup V} {c : V → ℕ}
  (C : Station b c a) (f : ∀ i : Op b c (a+2), PMF (Output i))
  (fee : Op b c (a+2) → M) (opening : M)

def visit (x : StreamState V a) (m : Balance V) :=
  Dialogue.Instruction.collect C.step f fee none (codes V a) (C.enter x m)

theorem visit_eq (x : StreamState V a) (m : Balance V) :
    C.visit f fee x m = Dialogue.logServe (q := panel b c (a+2)) f fee (schedule b c a x m.val) := by
  rw [visit,Dialogue.Instruction.collect_unroll,C.exact_turn]

/-- A remaining balance is passed only when a new turn starts. The
observer keeps all fees, including the last interrupted turn. -/
def replay : ℕ → StreamState V a → Balance V → Paid ((Option Bool × List V) × M)
  | 0, _, _ => Paid.ret ((some false,[]),0)
  | k+1, x, m => (C.visit f fee x m).bind fun z =>
      match z.1.1 with
      | none => PMF.pure (((none,[]),opening+z.1.2),m.val)
      | some (.inl h) => PMF.pure (((some h,[]),opening+z.1.2),z.2)
      | some (.inr (v,y)) =>
        (replay k y ⟨m.val-z.2,lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩).map
          (fun w => ((Scribe.keep v w.1.1,opening+z.1.2+w.1.2),z.2+w.2))

/-- Equality of the joint laws for *every* responder, opening and fee
function. The output list and the observations are never given to `step`. -/
theorem replay_eq (k : ℕ) (x : StreamState V a) (m : Balance V) :
    C.replay f fee opening k x m = record b c a f fee opening k x m.val := by
  induction k generalizing x m with
  | zero => rfl
  | succ k ih =>
    rw [replay,visit_eq,record]
    congr 1
    funext z
    rcases z with ⟨⟨_ | (_ | ⟨v,y⟩),r⟩,u⟩
    · rfl
    · rfl
    · simp only [ih]

end PathPrinting.Forest.Arbor.Station
