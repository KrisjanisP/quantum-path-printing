module

public import PathPrinting.UnitPrice
public import PathPrinting.Dialogue

@[expose] public section
noncomputable section
namespace PathPrinting

theorem Tree.positive {Ω X : Type} {q : Menu Ω} {f : Ω → X} {c : Ω → ℕ}
    (ht : Tree q f c) (hp : ∀ i, 0 < q.price i) {a b : Ω}
    (hne : f a ≠ f b) (w : Ω) : 0 < c w := by
  obtain ⟨t, he, hc⟩ := ht.dialogue
  cases t with
  | stop x =>
      apply False.elim
      apply hne
      rw [← he]
      rfl
  | ask i next =>
      exact lt_of_lt_of_le (Nat.lt_add_right _ (hp i)) (hc w)

namespace Forest.Search

open SimpleGraph MeasureTheory Confidence Schedule
open scoped PathPrinting.GraphFlow Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)
  [MeasurableSpace (Option G.edgeSet)] [MeasurableSingletonClass (Option G.edgeSet)]

set_option synthInstance.maxSize 512

theorem firstCall_pos (δ : ℝ) (x y : V)
    (z : Option (Q.Clock × Option (V × V)) × ℕ)
    (hz : z ∈ (Q.firstCall δ x y).support) : 0 < z.2 := by
  have hp : ∀ i, 0 < (Q.edgeMenu (Q.scanTrials δ) (Q.freshDraws δ)).price i := by
    rintro (t | ⟨u,j⟩)
    · exact Nat.mul_pos (by simp [scanTrials, trialsFor]) (Q.testSteps_pos t.2)
    · exact Schedule.steps_pos 17 (longClock_ge u.2.1)
  let a : Q.Observations (Q.freshDraws δ) × Q.Samples := (fun _ => 0, fun _ _ => none)
  let b : Q.Observations (Q.freshDraws δ) × Q.Samples := (fun _ => 1, fun _ _ => none)
  have hs : ∃ i, Q.stop (Q.slice a.1 none) = some i := by
    obtain ⟨i, _, hi, _⟩ := Schedule.first_some
      (fun t => Q.slice a.1 none (.inl t)) (1/128) ⟨0, by omega⟩ (by norm_num [a, slice])
    exact ⟨i, hi⟩
  have hn : Q.stop (Q.slice b.1 none) = none := by
    simp [stop, Schedule.first, Schedule.accepted, slice, b]
    norm_num
  have hne : (Q.run a.1 a.2 x y, Q.firstBill δ x y a.1 a.2) ≠
      (Q.run b.1 b.2 x y, Q.firstBill δ x y b.1 b.2) := by
    intro h
    have hrun := congrArg Prod.fst h
    obtain ⟨i, hi⟩ := hs
    simp [run, hi, hn] at hrun
  unfold firstCall queryLaw at hz
  obtain ⟨u,rfl⟩ := finiteLaw_support _ _ _ hz
  simpa only using Tree.positive
    (Q.first_strategy δ x y).tree
    hp hne (estimate (Q.scanTrials δ) (padSlots false (Q.takeQuery (Q.scanTrials δ) (Q.freshDraws δ) u).1),
      padSlots none (Q.takeQuery (Q.scanTrials δ) (Q.freshDraws δ) u).2)

end Forest.Search
end PathPrinting
