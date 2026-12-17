module

public import PathPrinting.Guarded

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.CutPlan.Calls

variable {V : Type} {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}

theorem Guarded.erase {x y : Q.Control r L} {n m B : ℕ} {write : Bool}
    {out : List V} {ts : List (ℕ × V)} {C : Q.Calls r L}
    (h : C.Guarded B write x n y m out ts) (hn : n ≤ B) :
    ∃ stream, C.Run x y stream ts ∧ out = (if write then stream else []) ∧
      m = n + charge Q ts ∧ m ≤ B := by
  induction h with
  | done a n =>
    exact ⟨[], Run.done a, by cases write <;> rfl, by simp [charge], hn⟩
  | @more a b d n m k out head ts step rest ih =>
    simp only [guardStep] at step
    split at step
    next hle =>
      cases he : C.step a with
      | none => simp [he] at step
      | some p =>
        rcases p with ⟨b', raw⟩
        simp only [he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at step
        obtain ⟨rfl, rfl, rfl⟩ := step
        obtain ⟨stream, hr, ho, hk, hkb⟩ := ih hle
        refine ⟨raw ++ stream, Run.more he hr, ?_, ?_, hkb⟩
        · cases write <;> simp_all
        · simp [charge, hk, Nat.add_assoc]
    next hnot => simp at step

theorem Run.unique_stop {x y z : Q.Control r L} {out out' : List V}
    {ts ts' : List (ℕ × V)} {C : Q.Calls r L}
    (h : C.Run x y out ts) (h' : C.Run x z out' ts')
    (hy : C.step y = none) (hz : C.step z = none) :
    y = z ∧ out = out' ∧ ts = ts' := by
  induction h generalizing z out' ts' with
  | done a =>
    cases h' with
    | done => exact ⟨rfl, rfl, rfl⟩
    | more step rest => rw [hy] at step; contradiction
  | @more a b d out head ts step rest ih =>
    cases h' with
    | done => rw [hz] at step; contradiction
    | @more _ b' z out' head' ts' step' rest' =>
      rw [step] at step'
      cases step'
      obtain ⟨rfl, rfl, rfl⟩ := ih rest' hy hz
      exact ⟨rfl, rfl, rfl⟩

end PathPrinting.Forest.CutPlan.Calls
