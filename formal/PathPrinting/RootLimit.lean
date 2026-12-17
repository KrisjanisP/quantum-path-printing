module

public import PathPrinting.Spaced

@[expose] public section
noncomputable section
namespace PathPrinting.SeedWalk

open BadWalk MeasureTheory ProbabilityTheory

variable {S D : Type} [Fintype S] [Fintype D] [Nonempty S] [Nonempty D]
  (move : D → Equiv.Perm S)
variable {L stride : ℕ}
  [MeasurableSpace (Tape S D stride L)] [MeasurableSingletonClass (Tape S D stride L)]

theorem any_visit (ρ : ℝ) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1)
    (hm : Expander.Mixes (transition move) uniform ρ) (B : Finset S) :
    (uniformOn (Set.univ : Set (Tape S D stride L))).real
      {w | ∃ i : Fin L, visit (replay move stride) w.1 w.2 i ∈ B} ≤
      (L : ℝ) * density B := by
  classical
  let μ := uniformOn (Set.univ : Set (Tape S D stride L))
  let A (i : Fin L) : Set (Tape S D stride L) :=
    {w | visit (replay move stride) w.1 w.2 i ∈ B}
  have hi (i : Fin L) : μ.real (A i) ≤ density B := by
    have h := spaced_bound (stride := stride) move ρ hρ hr hm B {i} (by simp)
    simpa [μ, A, badPositions] using h
  have hset : {w : Tape S D stride L |
      ∃ i : Fin L, visit (replay move stride) w.1 w.2 i ∈ B} = ⋃ i, A i := by
    ext w
    simp [A]
  rw [hset]
  change μ.real (⋃ i, A i) ≤ (L : ℝ) * density B
  calc
    _ ≤ ∑ i, μ.real (A i) := measureReal_iUnion_fintype_le A
    _ ≤ ∑ _i : Fin L, density B := Finset.sum_le_sum (by intro i _; exact hi i)
    _ = _ := by simp

theorem given_success {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S E : Set Ω) (hs : MeasurableSet S)
    (hp : μ.real Sᶜ ≤ 1/16) (ε : ℝ) (hf : μ.real (S ∩ E) ≤ ε) :
    (μ.real (S ∩ E)) / μ.real S ≤ 16/15 * ε := by
  have hc : μ.real Sᶜ = 1 - μ.real S := by
    simpa using (measureReal_compl (μ := μ) hs)
  have hs' : (15 : ℝ)/16 ≤ μ.real S := by linarith
  have hpos : 0 < μ.real S := by linarith
  have he : 0 ≤ ε := (measureReal_nonneg).trans hf
  apply (div_le_iff₀ hpos).2
  have hm := mul_nonneg he (sub_nonneg.mpr hs')
  nlinarith

end PathPrinting.SeedWalk
