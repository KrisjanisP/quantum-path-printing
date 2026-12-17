module

public import PathPrinting.DelayedDraw
public import PathPrinting.Rehearse

@[expose] public section
noncomputable section
namespace PathPrinting.SeedWalk

variable {A B : Type} {S E : Set A} {test : A → Paid Bool} {emit : A → Paid B}
  {out : B} {u v δ ε : ℝ} {k : ℕ}

theorem fixed_good (hu : 0 ≤ u) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (ht : ∀ a, a ∉ E → Paid.Meets (test a) (fun b => b = true ↔ a ∈ S) u δ)
    (hp : ∀ a, a ∉ E → a ∈ S → Paid.Meets (emit a) (· = out) v ε)
    (fallback : B) (w : Fin k → A) (h : Reliable S E w) :
    Paid.Meets (fixedTrials test emit fallback k w) (· = out) (k*u+v) (k*δ+ε) := by
  induction k with
  | zero => obtain ⟨j,_⟩ := h; exact Fin.elim0 j
  | succ k ih =>
    obtain ⟨j,hj,hprev,hsafe⟩ := h
    have hs := hsafe 0 (Fin.zero_le _)
    rw [fixedTrials,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,
      add_comm (k*u),add_comm (k*δ),add_assoc,add_assoc]
    apply (ht _ hs).seq (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) he)
    intro ok hok
    cases j using Fin.cases with
    | zero =>
      rw [ite_eq_left (hok.mpr hj)]
      exact (hp _ hs hj).weaken (fun _ hz => hz)
        (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hu))
        (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hd))
    | succ j =>
      have hn : ok ≠ true := fun h => hprev 0 (Fin.succ_pos j) (hok.mp h)
      rw [ite_eq_right hn]
      exact ih _ ⟨j,hj,fun i hi => hprev i.succ (Fin.succ_lt_succ_iff.mpr hi),
        fun i hi => hsafe i.succ (Fin.succ_le_succ_iff.mpr hi)⟩

theorem fresh_good [Fintype A] [Nonempty A] {η : ℝ}
    (hu : 0 ≤ u) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (ht : ∀ a, a ∉ E → Paid.Meets (test a) (fun b => b = true ↔ a ∈ S) u δ)
    (hp : ∀ a, a ∉ E → a ∈ S → Paid.Meets (emit a) (· = out) v ε)
    (fallback : B) (h : Forest.retryFailure S E k ≤ η) :
    Paid.Meets (freshTrials test emit fallback k) (· = out) (k*u+v) (η+(k*δ+ε)) := by
  rw [fresh_eq_fixed,← zero_add (k*u+v)]
  apply (uniformCall_good (Reliable S E (k := k)) h).seq
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) he)
  exact fixed_good hu hd he ht hp fallback

end PathPrinting.SeedWalk
