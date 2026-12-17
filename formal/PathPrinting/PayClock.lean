module

public import PathPrinting.LightCall
public import PathPrinting.PayRow
public import PathPrinting.BudgetGrant

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Balls Schedule

variable {V : Type} [Fintype V]

/-- Every final calibration pays for its selected row, even when it
chooses the fallback clock. The preliminary search also caps its reply. -/
theorem Kit.prepare_debit (A : Kit) (G : SimpleGraph V)
    (c : V → ℕ) (x y : V) {z : A.Setting × ℕ}
    (h : z ∈ (A.prepare G c x y).support) :
    z.1.1 ≤ A.b.K ∧ A.P.shots * steps (tick z.1.2) A.P.bits ≤ z.2 := by
  unfold Kit.prepare Paid.seq at h
  obtain ⟨a,ha,houter⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨b,hinner,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp houter
  unfold Paid.send at hinner
  obtain ⟨d,hd,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hinner
  have hk : a.1 ≤ A.b.K := by
    unfold Kit.preliminary Paid.send at ha
    obtain ⟨v,_,hv⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
    rw [← hv]
    exact Nat.min_le_right _ _
  unfold Settings.calibrate Confidence.finiteLaw at hd
  obtain ⟨ω,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hd
  refine ⟨hk,?_⟩
  simp only [Settings.report,Schedule.work,one_mul]
  exact (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans (Nat.le_add_left _ _)

theorem Kit.prepare_with {Q : Pricing} (A : Kit) (G : SimpleGraph V) (c : V → ℕ) (x y : V)
    (h : ∀ q : ℕ, q ≤ max A.P.levels (10+A.b.K+A.P.exponent) →
      Builds Q (A.P.calibrate G c x y (2^q))) : Builds Q (A.prepare G c x y) := by
  unfold prepare preliminary
  apply Builds.seq_support
  · refine (Builds.seek_below (A.P.levels+1) 0 ?_).send _
    intro q _ hq
    exact (h q ((show q ≤ A.P.levels by omega).trans (le_max_left _ _))).send Prod.snd
  · intro a ha
    have hk : a.1 ≤ A.b.K := by
      unfold Paid.send at ha
      obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
      exact Nat.min_le_right _ _
    have hq : 10+a.1+A.P.exponent ≤ 10+A.b.K+A.P.exponent :=
      Nat.add_le_add_right (Nat.add_le_add_left hk _) _
    exact (h _ (hq.trans (le_max_right _ _))).send _

theorem Kit.prepare_code (A : Kit) (G : SimpleGraph V) (c : V → ℕ) (x y : V) :
    Builds (Shot G c) (A.prepare G c x y) :=
  A.prepare_with G c x y (fun q _ => Shot.calibrate A.P G c x y q)

theorem Ten.grant_with {Q : Pricing} (P : Fin 10 → Settings) (A : Kit) (N B : ℝ)
    (G : SimpleGraph V) (c : V → ℕ) (x y : V) (z : A.Setting)
    (h : ∀ i, Builds Q ((P i).calibrate G c x y (2^(10+z.1+A.P.exponent)))) :
    Builds Q (grant P A N B G c x y z) :=
  (Builds.collect fun i => (h i).send
    (fun r => Real.sqrt (P i).θ * Calibration.clock r.1)).send _

theorem Ten.grant_code (P : Fin 10 → Settings) (A : Kit) (N B : ℝ)
    (G : SimpleGraph V) (c : V → ℕ) (x y : V) (z : A.Setting) :
    Builds (Shot G c) (grant P A N B G c x y z) :=
  grant_with P A N B G c x y z (fun i => Shot.calibrate (P i) G c x y _)

end PathPrinting.Electrical
