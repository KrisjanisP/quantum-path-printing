module

public import PathPrinting.Spans
public import PathPrinting.ProfileScale
public import PathPrinting.AllOptima

@[expose] public section
noncomputable section
namespace PathPrinting.Locality
open SimpleGraph PathEnergy GraphFlow

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}

def overlap (n : ℕ) (U σ γ : ℝ) :=
  ((Nat.log 2 n : ℝ) + 1) * (2602*U/(σ*γ^2))

/-- The family is fixed before choosing the disjoint spans or capacities.
The ball is in the original graph and centered at the span's first vertex. -/
structure Profiles (q : G.Walk x y) (U σ γ : ℝ) (f : Span q.length → V → ℝ) : Prop where
  range : ∀ I v, f I v ∈ Set.Icc (0:ℝ) 1
  outside : ∀ I v, ¬ G.Reachable x v → f I v = 0
  ball : ∀ I v, ClockReuse.Ball G (q.getVert I.left) v (U*I.len) → f I v = 1
  budget : ∀ I, energy G (f I) ≤ σ/(U*I.len)
  pointwise : ∀ s, Separate s → ∀ v, ∑ I ∈ s, (f I v)^2 ≤ overlap (Fintype.card V) U σ γ
  mass : ∀ s, Separate s → ∀ c : V → ℝ, (∀ v, 0 ≤ c v) →
    ∑ I ∈ s, OnePin.normSq c (f I) ≤ overlap (Fintype.card V) U σ γ *
      OnePin.mass (Slots.cut G x c)

lemma clip_ball (f : V → ℝ) (hf : f x = 1) {H σ : ℝ} (hH : 0 < H) (hσ : σ ≤ 1)
    (he : energy G f ≤ σ/(4*H)) {v : V} (hv : ClockReuse.Ball G x v H) :
    Calibration.clip (2*f v) = 1 := by
  obtain ⟨p,hp,hl⟩ := hv
  have h := (walk_bound G f p hp).trans (mul_le_mul_of_nonneg_right hl (energy_nonneg _ _))
  have hb := (le_div_iff₀ (by positivity : 0 < 4*H)).mp he
  unfold Calibration.clip
  apply min_eq_left
  apply le_trans _ (le_max_right _ _)
  rw [hf] at h
  nlinarith [sq_nonneg (f v - 1/2)]

lemma weighted_overlap {ι : Type*} (s : Finset ι) (f : ι → V → ℝ) (c : V → ℝ)
    (hc : ∀ v, 0 ≤ c v) {C : ℝ} (h : ∀ v, ∑ i ∈ s, (f i v)^2 ≤ C)
    (hout : ∀ i v, ¬G.Reachable x v → f i v = 0) :
    ∑ i ∈ s, OnePin.normSq c (f i) ≤ C * OnePin.mass (Slots.cut G x c) := by
  classical
  unfold OnePin.normSq OnePin.mass
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [← Finset.mul_sum]
  by_cases hv : G.Reachable x v
  · simpa [Slots.cut,hv,mul_comm] using mul_le_mul_of_nonneg_left (h v) (hc v)
  · simp [Slots.cut,hv,fun i => hout i v hv]

/-- Locality along a path (`lem:profiles`), with an explicit constant.
The path need not be shortest. -/
theorem path_profiles (q : G.Walk x y) (hq : q.IsPath) {γ U σ : ℝ}
    (h : Resists q γ) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hU : 1 ≤ U) (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    ∃ f, Profiles q U σ γ f := by
  obtain ⟨B,M,hB,hM,hscale,hbudget,hover⟩ := profile_scale hU hσ hσ' hγ hγ'
  choose g hg using fun I => seed_exists hq h I hγ hB hM hscale
  let f (I : Span q.length) (v : V) := Calibration.clip (2*g I v)
  have hrange (I : Span q.length) (v : V) : f I v ∈ Set.Icc (0:ℝ) 1 :=
    Calibration.clip_mem _
  have hout (I : Span q.length) (v : V) (hv : ¬ G.Reachable x v) : f I v = 0 := by
    simp [f,(hg I).outside v hv,Calibration.clip_zero]
  have he (I : Span q.length) : energy G (g I) ≤ σ/(4*(U*I.len)) :=
    (hg I).budget.trans (profile_energy hU hγ hM I.pos hbudget)
  have hp (s : Finset (Span q.length)) (hs : Separate s) (v : V) :
      ∑ I ∈ s, (f I v)^2 ≤ overlap (Fintype.card V) U σ γ := by
    have hsum := seed_overlap hq (B*M) _ g hg s hs v
    calc
      _ ≤ ∑ I ∈ s, 2 * g I v := by
        apply Finset.sum_le_sum
        intro I _
        have hf := hrange I v
        have hle : f I v ≤ 2*g I v := by
          unfold f Calibration.clip
          rw [max_eq_right (mul_nonneg (by norm_num) ((hg I).range v).1)]
          exact min_le_right _ _
        rw [sq]
        exact (mul_le_of_le_one_right hf.1 hf.2).trans hle
      _ = 2 * (∑ I ∈ s, g I v) := (Finset.mul_sum ..).symm
      _ ≤ 2 * (((Nat.log 2 (Fintype.card V)+1)*(4*(B*M)+1) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ overlap (Fintype.card V) U σ γ := by
        unfold overlap
        push_cast
        have hm := mul_le_mul_of_nonneg_left hover
          (show 0 ≤ (Nat.log 2 (Fintype.card V) : ℝ)+1 by positivity)
        linarith
  refine ⟨f,hrange,hout,?_,?_,hp,fun s hs c hc => weighted_overlap s f c hc (hp s hs) hout⟩
  · intro I v hv
    have hl := I.pos
    exact clip_ball _ (hg I).center (by positivity) hσ' (he I) hv
  · intro I
    calc
      _ ≤ 4 * energy G (g I) := ClockReuse.clip_double_energy G (g I)
      _ ≤ 4 * (σ/(4*(U*I.len))) := mul_le_mul_of_nonneg_left (he I) (by norm_num)
      _ = σ/(U*I.len) := by ring

/-- In the weak deletion-count setting a new optimum needs no new
deletion-count assumption to use the same locality estimate. -/
theorem optimum_profiles (p : G.Walk x y) (hp : p.IsPath) {β γ U σ : ℝ}
    (hβ : 0 < β) (h : DeletionCount p β) (hγ : 0 < γ) (hγβ : γ ≤ β/(32+33*β))
    (q : G.Walk x y) (hq : q.length = G.dist x y)
    (hU : 1 ≤ U) (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    ∃ f, Profiles q U σ γ f := by
  have hγ' : γ ≤ 1 := hγβ.trans ((div_le_iff₀ (by positivity : 0 < 32+33*β)).mpr (by linarith))
  exact path_profiles q (q.isPath_of_length_eq_dist hq)
    (fun _ _ => all_optima p hp hβ h hγ hγβ q hq) hγ hγ' hU hσ hσ'

end PathPrinting.Locality
