module

public import PathPrinting.PortalLoop

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open SimpleGraph Paid Finset

private theorem next_runs {V X : Type} {A : ℕ} {M : Pricing}
    {f : Table V X → Paid (Outcome V X)}
    (hf : ∀ t, Builds M (f t) ∧ Bound (f t) A) (y : Outcome V X) :
    Builds M (next f y) ∧ Bound (next f y) A := by
  cases y with
  | abort => exact ⟨Builds.ret _ _, ret_bound _ _⟩
  | remove e => exact ⟨Builds.ret _ _, ret_bound _ _⟩
  | done t => exact hf t

variable {V X : Type} [LinearOrder V] {read : Reader V X} {A : ℕ} {M : Pricing}

private theorem move_runs
    (hr : ∀ u v, Builds M (read u v) ∧ Bound (read u v) A)
    (es : List (Sym2 V)) (t : Table V X) (u v : V) :
    Builds M (move read es t u v) ∧ Bound (move read es t u v) A := by
  unfold move
  split
  · exact ⟨Builds.ret _ _, ret_bound _ _⟩
  · exact ⟨(hr u v).1.send _, (hr u v).2.send _⟩

private theorem row_runs
    (hr : ∀ u v, Builds M (read u v) ∧ Bound (read u v) A)
    (es : List (Sym2 V)) (u : V) (vs : List V) (t : Table V X) :
    Builds M (row read es u vs t) ∧ Bound (row read es u vs t) (vs.length*A) := by
  induction vs generalizing t with
  | nil => exact ⟨Builds.ret _ _, ret_bound _ _⟩
  | cons v vs ih =>
    rw [row, List.length_cons, Nat.succ_mul, Nat.add_comm (vs.length*A) A]
    have hm := move_runs hr es t u v
    have hn := next_runs (f := row read es u vs) ih
    exact ⟨hm.1.seq (fun y => (hn y).1), hm.2.seq (fun y => (hn y).2)⟩

private theorem rounds_runs
    (hr : ∀ u v, Builds M (read u v) ∧ Bound (read u v) A)
    (a b : V) (es : List (Sym2 V)) (k : ℕ) (W : Finset V) (t : Table V X) :
    Builds M (rounds read a b es k W t) ∧
      Bound (rounds read a b es k W t) (k*((points a b es).card*A)) := by
  induction k generalizing W t with
  | zero => exact ⟨Builds.ret _ _, ret_bound _ _⟩
  | succ k ih =>
    let Z := points a b es
    let u := pick Z W t b
    rw [rounds]
    split
    · exact ⟨Builds.ret _ _, ret_bound _ _⟩
    · rw [Nat.succ_mul, Nat.add_comm (k*(Z.card*A)) (Z.card*A)]
      have hrow := row_runs hr es u (queue Z W u) t
      have hb := hrow.2.weaken (Nat.mul_le_mul_right A (queue_length Z W u))
      have hn := next_runs (f := rounds read a b es k (insert u W)) (ih (insert u W))
      exact ⟨hrow.1.seq (fun y => (hn y).1), hb.seq (fun y => (hn y).2)⟩

/-- Every supported branch of one portal pass obeys the quadratic read cap. -/
theorem pass_runs (hr : ∀ u v, Builds M (read u v) ∧ Bound (read u v) A)
    (a b : V) (es : List (Sym2 V)) (H : ℕ) :
    Builds M (pass read a b es H) ∧
      Bound (pass read a b es H) ((points a b es).card*((points a b es).card*A)) :=
  rounds_runs hr a b es (points a b es).card ∅ (start a H)

end PathPrinting.Blocks.Portal
