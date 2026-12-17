module

public import PathPrinting.BitTable

@[expose] public section
noncomputable section
namespace PathPrinting

namespace Flat
variable {P : Pricing} {V S : Type} {r : Flat P V S} {f : S → ℕ} {u k : ℕ}
  {x : S} {ok : (Option Bool × List V) × ℕ → Prop} {t δ : ℝ}

/-- Adding the bound on the actual surcharge leaves the risk unchanged. -/
theorem assess_meets (h : ∀ x, f x ≤ u * debit (r x)) :
    (assess r f k x).Meets (fun y => ok y.1 ∧ (y.2:ℝ) ≤ u*t) t δ ↔
      (observe r k x).Meets ok t δ := by
  rw [← assess_send r f k x,Paid.meets_send_iff]
  unfold Paid.Meets Confidence.miss
  suffices hh : (assess r f k x).toOuterMeasure
        {z | ¬ ((ok z.1.1 ∧ (z.1.2:ℝ) ≤ u*t) ∧ (z.2:ℝ) ≤ t)} =
      (assess r f k x).toOuterMeasure {z | ¬ (ok z.1.1 ∧ (z.2:ℝ) ≤ t)} by rw [hh]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext z
  simp only [Set.mem_inter_iff,Set.mem_ofPred_eq]
  by_cases hz : z ∈ (assess r f k x).support
  · have hb : (z.1.2:ℝ) ≤ u*(z.2:ℝ) := by exact_mod_cast assess_bound h k x z hz
    have ht (hu : (z.2:ℝ) ≤ t) : (z.1.2:ℝ) ≤ u*t :=
      hb.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
    tauto
  · simp [hz]

end Flat

namespace Forest.ClockProgram
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a K M : ℕ} {c : V → ℕ} {hr : G.Reachable s t}

def meter (P : ClockProgram p a c) (f : Store V a → ℕ) (K M : ℕ) :=
  Flat.assess P.machine.next f (limit (Fintype.card V) a K M)
    (scaleLoad P.machine K M)

def bitRun (P : ClockProgram p a c) (D : P.Engines) := P.meter (P.fee D)

variable {P : ClockProgram p a c} {D : P.Engines}

theorem meter_send (P : ClockProgram p a c) (f : Store V a → ℕ) (K M : ℕ) :
    (P.meter f K M).send Prod.fst = scaleRun P.machine K M :=
  Flat.assess_send _ _ _ _

theorem bitRun_send (D : P.Engines) (K M : ℕ) :
    (P.bitRun D K M).send Prod.fst = scaleRun P.machine K M :=
  P.meter_send (P.fee D) K M

theorem meter_bound {f : Store V a → ℕ} {R : ℕ}
    (h : ∀ x, f x ≤ R * Flat.debit (P.machine.next x)) (hc : ScaleCompiled P.machine hr c)
    (hk : K ≤ Fintype.card V) (hm : M ≤ 2*(Fintype.card V)^2) :
    let n := Fintype.card V
    ∀ z ∈ (P.meter f K M).support,
      z.2 ≤ powerCutoff n K M ∧ z.1.2 ≤ R*z.2 ∧ z.1.1.2 ≤ 5*z.2+startup n a ∧
      z.1.1.1.2.length ≤ z.1.1.2 := by
  intro n z hz
  have he : (z.1.1,z.2) ∈ (scaleRun P.machine K M).support := by
    rw [← P.meter_send f]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
  obtain ⟨hw,hs,hl⟩ := (hc.law hk hm).2.2 _ he
  exact ⟨hw,Flat.assess_bound h _ _ z hz,hs,hl⟩

theorem Priced.bound (h : P.Priced D) (hc : ScaleCompiled P.machine hr c)
    (hk : K ≤ Fintype.card V) (hm : M ≤ 2*(Fintype.card V)^2) :
    let n := Fintype.card V
    let R := bitRate (Nat.clog 2 n)
    ∀ z ∈ (P.bitRun D K M).support,
      z.2 ≤ powerCutoff n K M ∧ z.1.2 ≤ R*z.2 ∧ z.1.1.2 ≤ 5*z.2+startup n a ∧
      z.1.1.1.2.length ≤ z.1.1.2 :=
  meter_bound h.fee_le hc hk hm

theorem Priced.joint (h : P.Priced D) {t δ : ℝ} {ok : (Option Bool × List V) × ℕ → Prop} :
    (P.bitRun D K M).Meets (fun y =>
      ok y.1 ∧ (y.2:ℝ) ≤ bitRate (Nat.clog 2 (Fintype.card V))*t) t δ ↔
      (scaleRun P.machine K M).Meets ok t δ :=
  Flat.assess_meets h.fee_le

end Forest.ClockProgram
end PathPrinting
