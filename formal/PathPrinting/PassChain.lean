module

public import PathPrinting.Paid
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

variable {I V : Type}

def chain (live : I → Bool) (attempt : I → Paid (Bool × List V))
    (print : I → Paid (List V)) : List I → Paid (List V)
  | [] => Paid.ret []
  | i :: l =>
      if live i then
        Paid.seq (attempt i) fun b => if b.1 then print i else chain live attempt print l
      else chain live attempt print l

theorem chain_good {live : I → Bool} {attempt : I → Paid (Bool × List V)}
    {print : I → Paid (List V)} {t δ : ℝ} {out : List V}
    (ht : 0 ≤ t) (hd : 0 ≤ δ) (l : List I) (j : I) (tail : List I)
    (hl : ∀ i ∈ l, live i = true → Paid.Meets (attempt i) (· = (false, [])) t δ)
    (hj : live j = true) (ha : Paid.Meets (attempt j) (· = (true, [])) t δ)
    (hp : Paid.Meets (print j) (· = out) t δ) :
    Paid.Meets (chain live attempt print (l ++ j :: tail)) (· = out)
      (((l.length + 2 : ℕ) : ℝ) * t) (((l.length + 2 : ℕ) : ℝ) * δ) := by
  induction l with
  | nil =>
      simpa [chain, hj, two_mul] using
        (ha.seq hd (fun a h => by simpa [h] using hp))
  | cons i l ih =>
      have htail := ih (fun k hk => hl k (List.mem_cons_of_mem i hk))
      by_cases hi : live i = true
      · have hstep := (hl i (List.mem_cons_self ..) hi).seq
          (f := fun b => if b.1 then print i else chain live attempt print (l ++ j :: tail))
          (s := ((l.length + 2 : ℕ) : ℝ) * t)
          (ε := ((l.length + 2 : ℕ) : ℝ) * δ)
          (mul_nonneg (by positivity) hd) (fun a h => by simpa [h] using htail)
        simpa [chain, hi, Nat.cast_add, Nat.cast_succ, Nat.cast_ofNat,
          add_mul, add_assoc, add_comm, add_left_comm] using hstep
      · have hi' : live i = false := by cases h : live i <;> simp_all
        simp only [List.cons_append, chain, hi', Bool.false_eq_true, ↓reduceIte]
        apply htail.weaken (fun _ h => h)
        · simp only [List.length_cons, Nat.cast_succ]
          nlinarith
        · simp only [List.length_cons, Nat.cast_succ]
          nlinarith

theorem chain_cap {live : I → Bool} {attempt : I → Paid (Bool × List V)}
    {print : I → Paid (List V)} {M : ℕ}
    (ha : ∀ i, Paid.Bound (attempt i) M) (hp : ∀ i, Paid.Bound (print i) M)
    (l : List I) : Paid.Bound (chain live attempt print l) ((l.length + 1) * M) := by
  induction l with
  | nil => simpa [chain] using Paid.ret_bound ([] : List V) M
  | cons i l ih =>
      by_cases hi : live i = true
      · simp only [chain, hi, ↓reduceIte]
        have hstep := (ha i).seq (N := (l.length + 1) * M)
          (f := fun a => if a.1 then print i else chain live attempt print l) (by
            intro a
            split
            · exact (hp i).weaken (by nlinarith)
            · exact ih)
        exact hstep.weaken (by simp only [List.length_cons]; nlinarith)
      · have hi' : live i = false := by cases h : live i <;> simp_all
        simp only [chain, hi', Bool.false_eq_true, ↓reduceIte]
        exact ih.weaken (by simp only [List.length_cons]; nlinarith)

end PathPrinting.Forest
