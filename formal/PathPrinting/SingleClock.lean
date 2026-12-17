module

public import PathPrinting.SingleUse
public import PathPrinting.QueryMenu

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Schedule
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

def clockScan (n k : ℕ) (j : ℕ) : ℕ → Dialogue (Q.edgeMenu n k) (Option Q.Clock)
  | 0 => .stop none
  | r+1 =>
    if hj : j ≤ Q.K then
      let i : Q.Clock := ⟨j, Nat.lt_succ_of_le hj⟩
      .ask (.inl (none, .inl (i, false))) (fun (v : ℝ) =>
        if v ≤ 1/128 then .stop (some i) else clockScan n k (j+1) r)
    else .stop none

theorem clockScan_eval (n k j r : ℕ) (w : Q.Observations k × Q.Samples) :
    (Q.clockScan n k j r).eval w = Q.scanClock w.1 j r := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    by_cases hj : j ≤ Q.K
    · simp only [clockScan, scanClock, dite_eq_left hj, Dialogue.eval, edgeMenu]
      by_cases h : w.1 (none, .inl (⟨j, Nat.lt_succ_of_le hj⟩, false)) ≤ 1/128
      · simp only [one_div] at h
        simp [h, Dialogue.eval]
      · simp only [one_div] at h
        simp [h]
        exact ih (j+1)
    · simp [clockScan, scanClock, hj, Dialogue.eval]

theorem clockScan_work (n k j r : ℕ) (w : Q.Observations k × Q.Samples) :
    (Q.clockScan n k j r).work w = Q.scanCharge n w.1 j r := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    by_cases hj : j ≤ Q.K
    · simp only [clockScan, scanCharge, dite_eq_left hj, Dialogue.work, edgeMenu]
      by_cases h : w.1 (none, .inl (⟨j, Nat.lt_succ_of_le hj⟩, false)) ≤ 1/128
      · simp only [one_div] at h
        simp [h, Dialogue.work, testSteps, ComponentTest.atClock]
      · simp only [one_div] at h
        simp [h, testSteps, ComponentTest.atClock]
        exact ih (j+1)
    · simp [clockScan, scanCharge, hj, Dialogue.work]

def clockPart (n k j : ℕ) : (Q.edgeMenu n k).Index → Prop
  | .inl (none, .inl (i, _)) => j ≤ i.val
  | _ => False

theorem clockScan_once (n k j r : ℕ) :
    (Q.clockScan n k j r).Once (Q.clockPart n k j) := by
  induction r generalizing j with
  | zero => trivial
  | succ r ih =>
    by_cases hj : j ≤ Q.K
    · simp only [clockScan, dite_eq_left hj, Dialogue.Once]
      refine ⟨by simp [clockPart], ?_⟩
      intro v
      split
      · trivial
      · apply (ih (j+1)).mono
        intro x hx
        refine ⟨?_, ?_⟩
        · cases x with
          | inl t =>
            rcases t with ⟨u, t⟩
            cases u <;> cases t <;> simp_all [clockPart]
            omega
          | inr t => simp [clockPart] at hx
        · intro he
          subst x
          simp [clockPart] at hx
    · simp [clockScan, hj, Dialogue.Once]

theorem clockScan_spec (n k : ℕ) :
    let t := Q.clockScan n k 0 (Q.K+1)
    t.Once (Q.clockPart n k 0) ∧ ∀ w,
      t.eval w = Q.stop (Q.slice w.1 none) ∧
      t.work w = prefixCost n (Q.endIndex (Q.stop (Q.slice w.1 none))+1) := by
  refine ⟨Q.clockScan_once n k 0 _, fun w => ?_⟩
  have h := Q.scan_spec n w.1 0 (Q.K+1) (by omega) (by simp)
  exact ⟨(Q.clockScan_eval n k 0 _ w).trans h.1, by
    rw [Q.clockScan_work]
    simpa [prefixCost] using h.2⟩

end PathPrinting.Forest.Search
