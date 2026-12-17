module

public import PathPrinting.StatePool

@[expose] public section
noncomputable section
namespace PathPrinting

abbrev Register (d : ℕ) := Fin d → Bool

/-- One finite-control instruction. Only the next register survives a
nonterminal instruction. Prices and distributions may depend on the
fixed input through the table. -/
inductive Operation (P : Pricing) (A : Type) (d : ℕ) : Type 1 where
  | halt (a : A)
  | spend (w : ℕ) (next : Register d)
  | ask {Y : Type} (p : PMF Y) (w : ℕ) (ok : P Y p w) (next : Y → Register d)

structure Plan (P : Pricing) (A : Type) (d : ℕ) where
  init : Register d
  step : Register d → Operation P A d

namespace Plan
variable {P : Pricing} {A : Type} {d : ℕ} (M : Plan P A d)

/-- The outer option distinguishes running out of simulation steps
from a genuine result, including a declared budget timeout. -/
def execute : ℕ → Register d → Paid (Option A)
  | 0, _ => Paid.ret none
  | k+1, s =>
    match M.step s with
    | .halt a => Paid.ret (some a)
    | .spend w s' => Paid.seq (PMF.pure ((),w)) fun _ => execute k s'
    | .ask p w _ next => (ticket p w).seq fun x => execute k (next x)

/-- All supported executions stop within the simulation bound. Every
debit fits before the next request, without conditioning on a good run. -/
def Safe : ℕ → Register d → ℕ → Prop
  | 0, _, _ => False
  | k+1, s, m =>
    match M.step s with
    | .halt _ => True
    | .spend w s' => w ≤ m ∧ Safe k s' (m-w)
    | .ask p w _ next => w ≤ m ∧ ∀ x ∈ p.support, Safe k (next x) (m-w)

def Runs (p : Paid A) (m : ℕ) :=
  ∀ k, 2^d ≤ k → M.Safe k M.init m ∧ M.execute k M.init = p.send some

end Plan

namespace Recipe
variable {P : Pricing} {A : Type} {d : ℕ}

def emitOp (enc : Recipe P A → Register d) : Recipe P A → Operation P A d
  | .stop a => .halt a
  | .reserve w t => .spend w (enc t)
  | .ask p w ok next => .ask p w ok (fun x => enc (next x))

open scoped Classical

/-- A single table implements the instruction of every member of the
pool. In particular, two different histories with the same residual
recipe select the very same register. -/
theorem compile_pool (W : Finset (Recipe P A)) (key : ↥W ↪ Register d)
    (t : Recipe P A) :
    ∃ (M : Plan P A d) (enc : Recipe P A → Register d),
      M.init = enc t ∧ ∀ r ∈ W, M.step (enc r) = r.emitOp enc := by
  let enc := fun r : Recipe P A => if h : r ∈ W then key ⟨r,h⟩ else fun _ => false
  let cmd := fun r : ↥W => r.val.emitOp enc
  let table := Function.extend key cmd (fun _ => t.emitOp enc)
  refine ⟨⟨enc t,table⟩,enc,rfl,fun r h => ?_⟩
  change table (enc r) = _
  rw [show enc r = key ⟨r,h⟩ by simp [enc,h]]
  exact key.injective.extend_apply cmd _ _

end Recipe
end PathPrinting
