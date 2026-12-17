module

public import PathPrinting.GroverFetch
public import PathPrinting.NeighborPort

@[expose] public section
noncomputable section
namespace PathPrinting.Grover
open Paid Physical Balls

def ticket (n r : ℕ) := if 0 < n then r*(2*window n+2) else 0

namespace Router
variable {V A : Type} {n w : ℕ} (R : Router V A n w) (O : A → Word w)

def recover : Option (Fin n) → Paid (Option V)
  | none => ret none
  | some i => PMF.pure (R.fetch O i)

theorem recover_eq (q : Option (Fin n)) :
    forget (R.recover O q) = PMF.pure (q.bind (R.answer O)) := by
  cases q with
  | none => exact forget_ret _
  | some i => simp [recover,forget,fetch_eq,PMF.pure_map]

theorem recover_bound (q : Option (Fin n)) : Bound (R.recover O q) 1 := by
  cases q with
  | none => exact ret_bound _ _
  | some i =>
    intro a ha
    obtain rfl : a = (R.answer O i,1) := by simpa [recover,fetch_eq] using ha
    exact le_rfl

/-- Every attempt uses the same predicate. No further attempts are
executed after the first verified hit. Recovery is a final fresh XOR. -/
def execute (r : ℕ) (f : V → Bool) : Paid (Option V) :=
  if hn : 0 < n then
    (repeatPaid (R.trial O hn f) r).seq (R.recover O)
  else ret none

theorem execute_bound (r : ℕ) (f : V → Bool) :
    Bound (R.execute O r f) (ticket n r) := by
  unfold execute ticket
  split
  · rename_i hn
    cases r with
    | zero =>
      simp [repeatPaid,Paid.seq,ret,recover,PMF.pure_bind,PMF.pure_map,Bound]
    | succ r =>
      refine ((repeatPaid_bound (R.trial_bound O hn f) (r+1)).seq (R.recover_bound O)).weaken ?_
      rw [Nat.mul_add _ _ 2]
      omega
  · exact ret_bound _ _

theorem execute_law (r : ℕ) (f : V → Bool) :
    reserve (forget (R.execute O r f)) (ticket n r) =
      (search (R.marks O f) r).send (fun q => q.bind (R.answer O)) := by
  unfold execute search ticket
  by_cases hn : 0 < n
  · simp only [dite_eq_left hn,ite_eq_left hn,forget_seq,forget_repeatPaid,trial_eq,recover_eq]
    simp only [reserve,send,PMF.map_comp,Function.comp_def]
    rw [PMF.map_bind]
    simp only [PMF.pure_map]
    rfl
  · simp [hn,forget,send,reserve,ret,PMF.pure_map]

variable {c : V → ℕ} {B : Bank V c} {v : V}

theorem locate_eq {R : Router V A (c v) w} {O : A → Word w}
    (h : R.answer O = B v) (r : ℕ) (f : V → Bool) :
    reserve (forget (R.execute O r f)) (ticket (c v) r) = locate B r v f := by
  rw [execute_law]
  unfold marks locate
  rw [h]

end Router
end PathPrinting.Grover
