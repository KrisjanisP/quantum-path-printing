module

public import PathPrinting.TableStack

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Table
open Paid

variable {V : Type} [LinearOrder V] {ask : Node V}

theorem Productive.rank_step (hp : Productive ask) {s u : State V} {i : ℕ}
    (ho : output s = none) (h : (u,i) ∈ (step ask s).support) :
    rank u + 1 ≤ rank s + 4*i := by
  cases s with
  | enter n X Y fs =>
    cases n with
    | zero =>
      have he : (u,i) = (State.leave [] fs,0) := by
        simpa [step, Paid.ret] using h
      cases he
      simp [rank]
    | succ n =>
      simp only [step, Paid.send] at h
      obtain ⟨⟨reply,j⟩, hj, he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      simp only [Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩
      cases reply with
      | inl g => simp [descend, rank]; omega
      | inr Z =>
        by_cases hz : Z.Nonempty
        · have hi := hp X Y Z j hz hj
          simp [descend, hz, rank, rankFrames]
          omega
        · simp [descend, hz, rank]; omega
  | leave g fs =>
    cases fs with
    | nil => simp [output] at ho
    | cons f fs =>
      cases f with
      | left n X Z Y =>
        have he : (u,i) = (State.enter n Z Y (.right X Z Y g :: fs),0) := by
          simpa [step, Paid.ret] using h
        cases he
        simp [rank, rankFrames]; omega
      | right X Z Y l =>
        have he : (u,i) = (State.leave (merge X Z Y l g) fs,0) := by
          simpa [step, Paid.ret] using h
        cases he
        simp [rank, rankFrames]

inductive Prefix (ask : Node V) (s : State V) : State V → ℕ → ℕ → Prop
  | start : Prefix ask s s 0 0
  | next {u v n k i} : Prefix ask s u n k → output u = none →
      (v,i) ∈ (step ask u).support → Prefix ask s v (n+1) (k+i)

theorem Prefix.charge {s u : State V} {n k : ℕ}
    (h : Prefix ask s u n k) (hp : Productive ask) :
    rank u + n ≤ rank s + 4*k := by
  induction h with
  | start => simp
  | next h ho hs ih =>
    have ht := hp.rank_step ho hs
    omega

end PathPrinting.Balls.Table
