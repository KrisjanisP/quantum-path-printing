module

public import PathPrinting.InspectAnchor
public import PathPrinting.InspectRamp
public import PathPrinting.InspectBudget

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open Electrical SimpleGraph Balls PathEnergy Finset Thin

variable {V : Type} [Fintype V] [DecidableEq V] {D T : SimpleGraph V} {a b : V}
    {p : T.Walk a b} {P : Settings} {H N w U : ℕ} {s : Finset ℕ}

/-- First make a unit-center tent, or take the constant function
near any kept vertex. The projection is fixed for the entire family. -/
theorem tents (ht : T ≤ D) (hp : p.IsPath) (hne : a ≠ b) (hs : Suppressed D a b w)
    {R : ℕ} (hR : 0 < R) :
    ∃ (F : ℕ → V → ℝ) (K : Finset ℕ) (u : V → ℕ), K.card ≤ 2*w+2 ∧
      (∀ i ≤ p.length, F i (p.getVert i) = 1) ∧
      (∀ i, energy D (F i) ≤ 2/(R:ℝ)) ∧
      ∀ i v, F i v ≠ 0 → ∃ j ∈ insert (u v) K, close R j i := by
  classical
  obtain ⟨π,hπ,he⟩ := anchor ht hp
  let K := (collect (kept (core D a b) a b)).image (index p)
  let bad (i : ℕ) := ∃ j ∈ K, close R j i
  let f (i : ℕ) (v : V) := if v ∈ p.support then ramp R i (index p v) else 0
  let F (i : ℕ) := if bad i then (fun _ : V => (1:ℝ)) else f i ∘ π
  have onpath (i k) (hk : k ≤ p.length) : f i (p.getVert k) = ramp R i k := by
    rw [show f i (p.getVert k) = _ from ite_eq_left (p.getVert_mem_support k),index_at hp hk]
  have card : K.card ≤ 2*w+2 := card_image_le.trans
    ((size_collect _).trans_le (kept_count hne (p.reachable.mono ht) hs.rank))
  refine ⟨F,K,fun v => index p (π v),card,?_,?_,?_⟩
  · intro i hi
    by_cases h : bad i
    · rw [show F i = _ from ite_eq_left h]
    · simp only [F,ite_eq_right h,Function.comp_apply,hπ _ (p.getVert_mem_support _),
        onpath _ _ hi,ramp_center]
  · intro i
    by_cases h : bad i
    · simp only [F,ite_eq_left h,energy_one]
      positivity
    have hzero (v) (hv : v ∈ kept (core D a b) a b) : f i v = 0 := by
      by_cases hv' : v ∈ p.support
      · simp only [f,ite_eq_left hv']
        by_contra hn
        have hclose := ramp_near hR hn
        exact h ⟨index p v,mem_image.mpr ⟨v,mem_collect.mpr hv,rfl⟩,hclose.2,hclose.1⟩
      · exact ite_eq_right hv'
    simp only [F,ite_eq_right h]
    exact (he _ (fun _ hv => ite_eq_right hv) hzero).trans (ramp_energy p hR _ (onpath i))
  · intro i v hv
    by_cases h : bad i
    · obtain ⟨j,hj,hij⟩ := h
      exact ⟨j,mem_insert_of_mem hj,hij⟩
    simp only [F,ite_eq_right h,Function.comp_apply,f] at hv
    have hnear := ramp_near hR (show ramp R i (index p (π v)) ≠ 0 by
      intro hz
      simp [hz] at hv)
    exact ⟨_,mem_insert_self _ _,hnear.2,hnear.1⟩

/-- Double and clip: a unit value at the start and low energy
suffice on the whole piece, with no geodesicity assumption. -/
theorem lanterns (ht : T ≤ D) (hp : p.IsPath) (hne : a ≠ b) (hs : Suppressed D a b w)
    (hP : Precision P) (hH : 1 ≤ H) (hu : 512 ≤ (U:ℝ)*P.θ) (hd : Sparse s (U*H) N) :
    ∃ F, Lantern D p P H s ((2*w+3)*N) F := by
  have hU : 0 < U := by
    by_contra! h
    norm_num [Nat.eq_zero_of_le_zero h] at hu
  have hh : (0:ℝ) < H := by exact_mod_cast hH
  obtain ⟨F,K,u,hk,hc,he,hf⟩ := tents ht hp hne hs (Nat.mul_pos hU hH)
  have hb (i) : energy D (F i) ≤ P.θ/(256*H) := by
    apply (he i).trans
    rw [div_le_div_iff₀ (by positivity) (by positivity),Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_right hu hh.le]
  refine ⟨fun i v => Calibration.clip (2*F i v),fun _ _ => Calibration.clip_mem _,?_,?_,?_⟩
  · intro i hi v hv
    refine Locality.clip_ball (F i) (hc i hi) hh (σ := P.θ/64) (by linarith [hP.small]) ?_ hv
    exact (hb i).trans_eq (by ring)
  · intro i
    apply (ClockReuse.clip_double_energy D (F i)).trans
    exact (mul_le_mul_of_nonneg_left (hb i) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)
  · intro v
    refine (hd.overlap K _ (fun _ => Calibration.clip_mem _) (u v) ?_).trans
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by omega)))
    intro i _ hi
    apply hf
    intro hz
    simp only [hz,mul_zero,Calibration.clip_zero,ne_eq,not_true_eq_false] at hi

end PathPrinting.Blocks.Inspection
