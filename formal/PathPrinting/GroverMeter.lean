module

public import PathPrinting.GroverSearch
public import PathPrinting.Timeout

@[expose] public section
noncomputable section
namespace PathPrinting.Grover
open Paid

variable {X Y : Type}

def forget (p : Paid X) : PMF X := p.map Prod.fst

theorem forget_seq (p : Paid X) (f : X → Paid Y) :
    forget (p.seq f) = (forget p).bind (fun x => forget (f x)) := by
  unfold forget Paid.seq
  rw [PMF.map_bind, PMF.bind_map]
  congr 1
  funext x
  rw [PMF.map_comp]
  rfl

theorem forget_ret (x : X) : forget (Paid.ret x) = PMF.pure x := by
  exact PMF.pure_map Prod.fst (x, 0)

theorem forget_reserve (p : PMF X) (k : ℕ) : forget (reserve p k) = p := by
  rw [forget, reserve, PMF.map_comp]
  exact PMF.map_id p

def fallback (p q : Paid (Option X)) : Paid (Option X) :=
  p.seq fun a => match a with
    | none => q
    | some i => Paid.ret (some i)

def repeatPaid (p : Paid (Option X)) : ℕ → Paid (Option X)
  | 0 => Paid.ret none
  | r+1 => fallback p (repeatPaid p r)

theorem forget_fallback (p q : Paid (Option X)) :
    forget (fallback p q) = next (forget p) (forget q) := by
  rw [fallback, forget_seq, next]
  congr 1
  funext a
  cases a <;> simp [forget_ret]

theorem forget_repeatPaid (p : Paid (Option X)) (r : ℕ) :
    forget (repeatPaid p r) = retry (forget p) r := by
  induction r with
  | zero => simp [repeatPaid, retry, forget_ret]
  | succ r ih => simp [repeatPaid, retry, forget_fallback, ih]

theorem fallback_bound {p q : Paid (Option X)} {m n : ℕ}
    (hp : Bound p m) (hq : Bound q n) : Bound (fallback p q) (m+n) := by
  apply hp.seq
  intro a
  cases a with
  | none => exact hq
  | some i => exact ret_bound _ _

theorem repeatPaid_bound {p : Paid (Option X)} {m : ℕ}
    (hp : Bound p m) (r : ℕ) : Bound (repeatPaid p r) (r*m) := by
  induction r with
  | zero => simpa [repeatPaid] using ret_bound (none : Option X) 0
  | succ r ih =>
    simpa [repeatPaid, Nat.succ_mul, Nat.add_comm] using fallback_bound hp ih

end PathPrinting.Grover
