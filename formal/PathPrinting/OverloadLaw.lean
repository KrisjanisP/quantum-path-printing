module

public import PathPrinting.Paid
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open scoped BigOperators

def overloadedCall {I : Type} [DecidableEq I] (ask : I → Paid (ℕ × ℕ))
    (b : ℕ) : List I → Paid (Finset I × ℕ)
  | [] => Paid.ret (∅, 0)
  | j :: l => Paid.seq (ask j) fun answer =>
      Paid.send (overloadedCall ask b l) fun result =>
        (if b < answer.1 then insert j result.1 else result.1, answer.2 + result.2)

theorem overloadedCall_good {I : Type} [DecidableEq I]
    {ask : I → Paid (ℕ × ℕ)} {ans : I → ℕ × ℕ} {t δ : ℝ}
    (hd : 0 ≤ δ)
    (hask : ∀ j, Paid.Meets (ask j) (· = ans j) ((ans j).2 * t) δ)
    (b : ℕ) (l : List I) (hl : l.Nodup) :
    Paid.Meets (overloadedCall ask b l)
      (· = (l.toFinset.filter (fun j => b < (ans j).1),
        ∑ j ∈ l.toFinset, (ans j).2))
      (((∑ j ∈ l.toFinset, (ans j).2 : ℕ) : ℝ) * t) (l.length * δ) := by
  induction l with
  | nil =>
      simpa [overloadedCall] using
        (Paid.ret_meets (P := fun x : Finset I × ℕ => x = (∅, 0))
          (a := (∅, 0)) rfl (t := 0) (by norm_num) (δ := 0) (by norm_num))
  | cons j l ih =>
      have hn : j ∉ l.toFinset := by simpa using (List.nodup_cons.mp hl).1
      have htail := ih (List.nodup_cons.mp hl).2
      have hs := (hask j).seq (mul_nonneg (Nat.cast_nonneg _) hd) (fun a ha =>
        (htail.send (g := fun result =>
          (if b < a.1 then insert j result.1 else result.1, a.2 + result.2))
          (R := fun x => x =
            (if b < (ans j).1 then insert j (l.toFinset.filter (fun k => b < (ans k).1))
              else l.toFinset.filter (fun k => b < (ans k).1),
              (ans j).2 + ∑ k ∈ l.toFinset, (ans k).2))
          (by intro x hx; subst a; subst x; rfl)))
      simpa [overloadedCall, List.toFinset_cons, Finset.filter_insert,
        Finset.sum_insert hn, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, add_comm] using hs

theorem overloadedCall_cap {I : Type} [DecidableEq I]
    {ask : I → Paid (ℕ × ℕ)} {M : ℕ} (h : ∀ j, Paid.Bound (ask j) M)
    (b : ℕ) (l : List I) :
    Paid.Bound (overloadedCall ask b l) (l.length * M) := by
  induction l with
  | nil => simpa [overloadedCall] using Paid.ret_bound (∅, 0) 0
  | cons j l ih =>
      simpa [overloadedCall, List.length_cons, Nat.succ_mul, Nat.add_comm] using
        (h j).seq (fun a => ih.send (fun result =>
          (if b < a.1 then insert j result.1 else result.1, a.2 + result.2)))

end PathPrinting.Forest
