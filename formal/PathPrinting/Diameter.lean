module

public import PathPrinting.HashWalk
public import PathPrinting.Descent
public import PathPrinting.Branch

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash SeedWalk ProbabilityTheory MeasureTheory
variable {V : Type} {G : SimpleGraph V} (Q : CutPlan G)

lemma root_density (hQ : Q.Valid) :
    (Q.L:ℝ) * density (excess (Q.segment Q.route) (Q.bucket 0) 0) ≤ 1/16 := by
  have h := nonzero_bound hQ.bits (Q.segment Q.route) (Q.bucket 0)
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg Q.L)).trans
  rw [hitMean,Q.segment_card _ hQ.path,Q.rate_eq hQ _ (Nat.zero_le _)]
  have hp : (0:ℝ) < Q.h 0 := by exact_mod_cast Q.h_pos hQ _ (Nat.zero_le _)
  have hi : (16:ℝ) * Q.L * Q.route.length ≤ Q.h 0 := by exact_mod_cast hQ.initial
  field_simp
  linarith

variable {u z stride : ℕ} (e : Torus u ≃ Seed Q.r × Bits z)

def survive (stride : ℕ) : Set (Coins u stride Q.L) :=
  {w | Q.rootOK (seeds e w)}

def breach (stride : ℕ) : Set (Coins u stride Q.L) :=
  {w | ¬ Q.Safe (seeds e w)}

variable [MeasurableSpace (Coins u stride Q.L)] [MeasurableSingletonClass (Coins u stride Q.L)]

theorem root_survival (hQ : Q.Valid) :
    (uniformOn Set.univ).real (Q.survive e stride)ᶜ ≤ 1/16 := by
  apply le_trans _ (Q.root_density hQ)
  apply (measureReal_mono ?_).trans (any_seed (L := Q.L) (stride := stride) e _)
  intro w hw
  exact (Q.root_iff hQ (seeds e w)).mp hw

variable [Fintype V]

def tests := (Q.m+1) * (Fintype.card V)^2 + Fintype.card V

lemma test_count : Fintype.card Q.Challenge = Q.tests := by
  simp [Challenge, tests, Fintype.card_sum, Fintype.card_prod, pow_two]

def risk : ℝ := Q.tests * ((2:ℝ)^Q.L * (2*(1/(Q.N:ℝ)^6))^((Q.L+1)/2-1))

theorem simultaneous (hQ : Q.Valid) (hs : rate^stride ≤ 1/(Q.N:ℝ)^6) :
    (uniformOn Set.univ).real (Q.breach e stride) ≤ Q.risk := by
  rw [risk,← Q.test_count]
  apply (measureReal_mono ?_).trans (seed_majorities e hQ.positions _ hs Q.taboo (Q.density_le hQ))
  intro w hw
  have hn : ¬ Q.Good (seeds e w) := fun hg => hw (Q.safe hQ hg)
  obtain ⟨a,ha⟩ := not_forall.mp hn
  exact ⟨a,le_of_not_gt ha⟩

/-- Conditional failure after an exact survival test. One event covers
all depths, all surviving subintervals and all pairs in their graphs. -/
theorem diameter (hQ : Q.Valid) (hs : rate^stride ≤ 1/(Q.N:ℝ)^6) :
    let μ := uniformOn (Set.univ : Set (Coins u stride Q.L))
    15/16 ≤ μ.real (Q.survive e stride) ∧
      μ.real (Q.survive e stride ∩ Q.breach e stride) / μ.real (Q.survive e stride)
        ≤ 16/15 * Q.risk := by
  have hm := (Q.survive e stride).toFinite.measurableSet
  have hr := Q.root_survival (stride := stride) e hQ
  constructor
  · rw [measureReal_compl hm,probReal_univ] at hr
    linarith
  exact given_success _ _ _ hm hr _ ((measureReal_mono Set.inter_subset_right).trans
    (Q.simultaneous e hQ hs))

end PathPrinting.Forest.CutPlan
