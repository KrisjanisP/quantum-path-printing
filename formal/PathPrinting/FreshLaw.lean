module

public import PathPrinting.Fresh
public import PathPrinting.Amplify

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.Search

open MeasureTheory Schedule
open scoped PathPrinting.GraphFlow

variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

def Wins {k : ℕ} (e : Q.Observations k) (ω : Q.Samples) : Prop :=
  ∃ i : Q.Clock, Q.stop (Q.slice e none) = some i ∧
    Q.volume ≤ (tick i:ℝ)^2 / Q.H ∧ (tick i:ℝ)^2 / Q.H ≤ 1024 * Q.volume ∧
    ∀ ⦃x y⦄ (p : G.Walk x y), p.IsPath → G.Reachable Q.root x →
      Q.run e ω x y = some (i,scan Q.P p)

theorem wins {k : ℕ} (hQ : Q.Valid) (e : Q.Observations k) (ω : Q.Samples)
    (ha : Q.Sound e) (hh : Q.Covers k ω) : Q.Wins e ω := by
  obtain ⟨i, hs, hi, hl, hu⟩ := Q.calibrate hQ (Q.slice e none) (ha none)
  refine ⟨i, hs, hl, hu, ?_⟩
  intro x y p hp hx
  rw [run, hs, Option.map_some, Q.drive_correct hQ e ha ω hh i hi p hp hx]

def freshDraws (δ : ℝ) := drawsFor (Fintype.card Q.FreshRow) δ

def freshTrials (δ : ℝ) := trialsFor (Fintype.card (Q.FreshTest (Q.freshDraws δ))) δ

variable [MeasurableSpace (Option G.edgeSet)] [MeasurableSingletonClass (Option G.edgeSet)]

def freshLaw (k : ℕ) :=
  (Confidence.batch (fun t : Q.FreshTest k => Q.mean t.2) (fun t => Q.mean_range t.2)).prod
    (Measure.infinitePi (fun a : Q.FreshRow =>
      Measure.infinitePi (fun _ : ℕ => (Q.pmf a.2).toMeasure)))

instance freshLaw_probability (k : ℕ) : IsProbabilityMeasure (Q.freshLaw k) := by
  unfold freshLaw
  infer_instance

theorem fresh_allow (hQ : Q.Valid) (δ : ℝ) (hδ : 0 < δ)
    {T : ℕ} (htop : Fintype.card (Q.FreshTest (Q.freshDraws δ)) ≤ T) :
    (Q.freshLaw (Q.freshDraws δ)).real {u | ¬ Q.Wins
      (Confidence.estimate (trialsFor T δ) u.1) u.2} ≤ δ := by
  classical
  let : Nonempty V := ⟨Q.root⟩
  let : NeZero (rounds V) := ⟨by simp [rounds]⟩
  have ht : 0 < Fintype.card (Q.FreshTest (Q.freshDraws δ)) := Fintype.card_pos
  have hr : 0 < Fintype.card Q.FreshRow := Fintype.card_pos
  obtain ⟨η, hn, hη, hl, hb⟩ := fit_budget _ _ (ht.trans_le htop) hr δ hδ
  have h := Confidence.joint_spec (fun t : Q.FreshTest (Q.freshDraws δ) => Q.mean t.2)
    (fun t => Q.mean t.2) (fun t => Q.mean_range t.2) (1/65536) 0 η
    (trialsFor T δ) hn (by norm_num) hη (by simp) hl
    (fun a : Q.FreshRow => (Q.pmf a.2).toMeasure)
    (fun a => Q.desired a.2) (fun a => (Q.desired a.2).toFinite.measurableSet)
    (Q.freshDraws δ) (fun a => Q.row_mass hQ a.2) Q.Wins
    (fun est ω ha hh => Q.wins hQ est ω (by
      intro p t
      simpa only [Accurate, slice, add_zero] using ha (p,t)) hh)
  rw [show (1:ℝ)-7/100 = 93/100 by norm_num] at h
  exact h.trans ((add_le_add_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr htop) hη.le) _).trans hb)

theorem fresh_confident (hQ : Q.Valid) (δ : ℝ) (hδ : 0 < δ) :
    (Q.freshLaw (Q.freshDraws δ)).real {u | ¬ Q.Wins
      (Confidence.estimate (Q.freshTrials δ) u.1) u.2} ≤ δ :=
  Q.fresh_allow hQ δ hδ le_rfl

end PathPrinting.Forest.Search
