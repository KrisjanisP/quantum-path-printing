module

public import PathPrinting.Strategy

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Schedule
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G) {k : ℕ}

def prefixCost (n l : ℕ) := n * ∑ j ∈ Finset.range l, steps (tick j) 11

def scanClock (e : Q.Observations k) (j : ℕ) : ℕ → Option Q.Clock
  | 0 => none
  | r+1 =>
    if hj : j ≤ Q.K then
      let i : Q.Clock := ⟨j,Nat.lt_succ_of_le hj⟩
      if e (none,.inl (i,false)) ≤ 1/128 then some i else scanClock e (j+1) r
    else none

def scanCharge (n : ℕ) (e : Q.Observations k) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 =>
    if hj : j ≤ Q.K then
      let i : Q.Clock := ⟨j,Nat.lt_succ_of_le hj⟩
      n * steps (tick j) 11 +
        if e (none,.inl (i,false)) ≤ 1/128 then 0 else scanCharge n e (j+1) r
    else 0

def endIndex (o : Option Q.Clock) : ℕ := o.elim Q.K Fin.val

lemma scan_spec (n : ℕ) (e : Q.Observations k) (j r : ℕ) (hr : j+r = Q.K+1)
    (hprev : ∀ i : Q.Clock, i.val < j → 1/128 < e (none,.inl (i,false))) :
    Q.scanClock e j r = Q.stop (Q.slice e none) ∧
    prefixCost n j + Q.scanCharge n e j r =
      prefixCost n (Q.endIndex (Q.stop (Q.slice e none))+1) := by
  let a : Index Q.K → ℝ := fun t => e (none,.inl t)
  change Q.scanClock e j r = first a (1/128) ∧
    prefixCost n j + Q.scanCharge n e j r = prefixCost n (Q.endIndex (first a (1/128))+1)
  induction r generalizing j with
  | zero =>
    have h : ¬ (accepted a (1/128)).Nonempty := by
      rintro ⟨i,hi⟩
      exact (hprev i (by have := i.isLt; omega)).not_ge (Finset.mem_filter.mp hi).2
    rw [first,dite_eq_right h]
    simp [scanClock,scanCharge,endIndex,show j = Q.K+1 by omega]
  | succ r ih =>
    have hj : j ≤ Q.K := by omega
    let i : Q.Clock := ⟨j,Nat.lt_succ_of_le hj⟩
    have heq : prefixCost n j + n * steps (tick j) 11 = prefixCost n (j+1) := by
      rw [prefixCost,prefixCost,Finset.sum_range_succ,mul_add]
    rw [scanClock,scanCharge,dite_eq_left hj,dite_eq_left hj]
    by_cases h : e (none,.inl (i,false)) ≤ 1/128
    · have hfirst := first_eq a (1/128) i h (fun u hu => hprev u hu)
      simp only [hfirst,show (⟨j,Nat.lt_succ_of_le hj⟩ : Q.Clock) = i from rfl,
        ite_eq_left h,add_zero,heq]
      exact ⟨True.intro,rfl⟩
    have hnew (u : Q.Clock) (hu : u.val < j+1) :
        1/128 < e (none,.inl (u,false)) := by
      by_cases hl : u.val < j
      · exact hprev u hl
      have hu' : u = i := Fin.ext (by show u.val = j; omega)
      exact hu'.symm ▸ lt_of_not_ge h
    simp only [show (⟨j,Nat.lt_succ_of_le hj⟩ : Q.Clock) = i from rfl,ite_eq_right h,
      ← add_assoc,heq]
    exact ih (j+1) (by omega) hnew

lemma scan_strategy (n k j r : ℕ) :
    Q.Strategy n k (fun e _ => Q.scanClock e j r) (fun e _ => Q.scanCharge n e j r) := by
  induction r generalizing j with
  | zero => exact Strategy.pure none
  | succ r ih =>
    by_cases hj : j ≤ Q.K
    · let i : Q.Clock := ⟨j,Nat.lt_succ_of_le hj⟩
      simp only [scanClock,scanCharge,dite_eq_left hj]
      exact Strategy.bind (Q := Q) (n := n) (k := k)
        (fun v e _ => if v ≤ 1/128 then some i else Q.scanClock e (j+1) r)
        (fun v e _ => if v ≤ 1/128 then 0 else Q.scanCharge n e (j+1) r)
        (Strategy.test (none,.inl (i,false))) (by
          intro v
          by_cases h : v ≤ 1/128
          · simp only [ite_eq_left h]
            exact Strategy.pure _
          · simp only [ite_eq_right h]
            exact ih _)
    · simp only [scanClock,scanCharge,dite_eq_right hj]
      exact Strategy.pure _

theorem stop_strategy (n k : ℕ) :
    Q.Strategy n k (fun e _ => Q.stop (Q.slice e none))
      (fun e _ => prefixCost n (Q.endIndex (Q.stop (Q.slice e none))+1)) := by
  have h (e : Q.Observations k) := Q.scan_spec n e 0 (Q.K+1) (by omega) (by simp)
  have hc : (fun (e : Q.Observations k) (_ : Q.Samples) => Q.scanCharge n e 0 (Q.K+1)) =
      fun e _ => prefixCost n (Q.endIndex (Q.stop (Q.slice e none))+1) := by
    funext e _
    simpa [prefixCost] using (h e).2
  have hs : (fun (e : Q.Observations k) (_ : Q.Samples) => Q.scanClock e 0 (Q.K+1)) =
      fun e _ => Q.stop (Q.slice e none) := by
    funext e _
    exact (h e).1
  rw [← hc,← hs]
  exact Q.scan_strategy _ _ _ _

end PathPrinting.Forest.Search
