module

public import PathPrinting.Observations
public import PathPrinting.Majority

@[expose] public section
noncomputable section
namespace PathPrinting.SeedWalk

open BadWalk MeasureTheory ProbabilityTheory

variable {S D : Type} [Fintype S] [Fintype D] [Nonempty S] [Nonempty D]
  (move : D → Equiv.Perm S)

def density (B : Finset S) : ℝ := B.card / (Fintype.card S:ℝ)

omit [Nonempty S] in
lemma density_nonneg (B : Finset S) : 0 ≤ density B := by unfold density; positivity

lemma density_le_one (B : Finset S) : density B ≤ 1 := by
  have h : (0:ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  rw [density, div_le_iff₀ h, one_mul]
  exact_mod_cast Finset.card_le_univ B

variable {L : ℕ}

theorem selected_bound [MeasurableSpace (Word S D L)] [MeasurableSingletonClass (Word S D L)]
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1)
    (hm : Expander.Mixes (transition move) uniform ρ)
    (B : Finset S) (s : Finset (Fin L)) (hs : 0 < s.card) :
    (uniformOn (Set.univ : Set (Word S D L))).real {w | s ⊆ badPositions move B w} ≤
      density B * (density B + (1-density B)*ρ)^(s.card-1) := by
  rw [selected_probability]
  obtain ⟨a,ds,hl,hd,h⟩ := compress B (transition move) (transition_const _ _)
    (List.ofFn (selected s)) (by rwa [selected_count])
  rw [selected_count] at hl
  rw [h,avg,iterate_sum,← hl,Nat.add_sub_cancel]
  simpa only [pow_one,density] using
    survival_bound B (transition move) ρ hρ hr hm 1 ds hd

abbrev Tape (S D : Type) (stride L : ℕ) := Word S (Fin stride → D) L

variable {stride : ℕ}
  [MeasurableSpace (Tape S D stride L)] [MeasurableSingletonClass (Tape S D stride L)]

/-- Uniform initial state and an independent uniform word of labels;
selected observations are taken just before their respective blocks. -/
theorem spaced_bound (ρ : ℝ) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1)
    (hm : Expander.Mixes (transition move) uniform ρ)
    (B : Finset S) (s : Finset (Fin L)) (hs : 0 < s.card) :
    (uniformOn (Set.univ : Set (Tape S D stride L))).real
      {w | s ⊆ badPositions (replay move stride) B w} ≤
      density B * (density B + (1-density B)*ρ^stride)^(s.card-1) := by
  apply selected_bound (replay move stride) _ (pow_nonneg hρ _)
    (pow_le_one₀ hρ hr) _ B s hs
  rw [replay_transition]
  exact hm.pow hρ stride

/-- A fixed family can be covered in advance of the adaptive traversal.
The positions tested inside each majority need not be consecutive. -/
theorem many_bad {A : Type} [Fintype A] (hL : 0 < L)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1)
    (hm : Expander.Mixes (transition move) uniform ρ)
    (ε : ℝ) (hmix : ρ^stride ≤ ε)
    (B : A → Finset S) (hb : ∀ a, density (B a) ≤ ε) :
    (uniformOn (Set.univ : Set (Tape S D stride L))).real
      {w | ∃ a, L ≤ 2*(badPositions (replay move stride) (B a) w).card} ≤
      Fintype.card A * ((2:ℝ)^L * (2*ε)^((L+1)/2-1)) := by
  have he : 0 ≤ ε := (pow_nonneg hρ stride).trans hmix
  apply all_majorities _ (fun a => badPositions (replay move stride) (B a)) _
    (by positivity)
  intro a s hs
  have hn := density_nonneg (B a)
  have hu := density_le_one (B a)
  have hp := pow_nonneg hρ stride
  apply (spaced_bound (stride := stride) move ρ hρ hr hm (B a) s (by omega)).trans
  rw [hs]
  have hn' : 0 ≤ density (B a) + (1-density (B a))*ρ^stride :=
    add_nonneg hn (mul_nonneg (sub_nonneg.mpr hu) hp)
  have hu' : density (B a) + (1-density (B a))*ρ^stride ≤ 2*ε := by
    nlinarith [hb a,mul_nonneg hn hp]
  exact (mul_le_of_le_one_left (pow_nonneg hn' _) hu).trans
    (pow_le_pow_left₀ hn' hu' _)

end PathPrinting.SeedWalk
