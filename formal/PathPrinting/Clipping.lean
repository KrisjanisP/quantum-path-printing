module

public import PathPrinting.Voltage

@[expose] public section

noncomputable section
namespace PathPrinting.Flow
open scoped BigOperators
variable {V E : Type*} [Fintype E]

/-- The oriented single-edge flow has the corresponding endpoint demand. -/
lemma unitFlow_single [DecidableEq E] (G : Net V E) (i : E) :
    UnitFlow G (G.tail i) (G.head i) (fun j => if j = i then 1 else 0) := by
  classical
  intro q
  simp [grad]

/-- A unit gradient admits a representative clipped to its terminal values,
    including on components not connected to either terminal. -/
theorem exists_clipped_potential {G : Net V E} {x y : V} {f : E → ℝ} {p : V → ℝ}
    (hf : UnitFlow G x y f) (hp : f = grad G p) :
    ∃ u : V → ℝ, f = grad G u ∧
      (∀ v, p y ≤ u v ∧ u v ≤ p x) ∧ u x = p x ∧ u y = p y := by
  classical
  have h : ∀ i, f i = 0 ∨ f i = grad G p i := fun i => Or.inr (congrFun hp i)
  have hxy : p y ≤ p x := by
    have he := potential_diff_eq_energy hf h
    have hn := energy_nonneg f
    linarith
  let u : V → ℝ := fun v => min (p x) (max (p y) (p v))
  have hu (v : V) (hv1 : p y ≤ p v) (hv2 : p v ≤ p x) : u v = p v := by
    simp [u, max_eq_right hv1, min_eq_right hv2]
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · funext i
    rw [hp]
    by_cases hlt : p (G.head i) < p (G.tail i)
    · have ho := potential_order hf (unitFlow_single G i) h (fun j _ => congrFun hp j) hlt
      have ht := hu (G.tail i) (by linarith [ho.2]) ho.1
      have hh := hu (G.head i) ho.2 (by linarith [ho.1])
      simp [grad, ht, hh]
    · by_cases hgt : p (G.tail i) < p (G.head i)
      · let g : E → ℝ := fun j => -(if j = i then 1 else 0)
        have hg : UnitFlow G (G.head i) (G.tail i) g := by
          intro q
          have hs := unitFlow_single G i q
          dsimp [g]
          simp only [neg_mul, Finset.sum_neg_distrib, hs]
          ring
        have ho := potential_order hf hg h (fun j _ => congrFun hp j) hgt
        have ht := hu (G.tail i) ho.2 (by linarith [ho.1])
        have hh := hu (G.head i) (by linarith [ho.2]) ho.1
        simp [grad, ht, hh]
      · have heq : p (G.tail i) = p (G.head i) := by linarith
        simp [grad, u, heq]
  · intro v
    dsimp [u]
    exact ⟨le_min hxy (le_max_left _ _), min_le_left _ _⟩
  · exact hu x hxy (le_refl _)
  · exact hu y (le_refl _) hxy

/-- When the unit demand is infeasible, a bounded zero-gradient potential
    separates the terminals. -/
theorem exists_separator_of_no_unitFlow {G : Net V E} {x y : V}
    (hn : ¬ ∃ f, UnitFlow G x y f) :
    ∃ r : V → ℝ, r x = 1 ∧ r y = -1 ∧
      (∀ v, |r v| ≤ 1) ∧ grad G r = 0 := by
  classical
  let reach (v : V) := ∃ f, UnitFlow G x v f
  let r : V → ℝ := fun v => if reach v then 1 else -1
  have hx : reach x := by
    refine ⟨0, ?_⟩
    intro q
    simp
  have hy : ¬ reach y := hn
  have hedge (i : E) : reach (G.tail i) ↔ reach (G.head i) := by
    have hs := unitFlow_single G i
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨fun j => f j + (if j = i then 1 else 0), ?_⟩
      intro q
      simp only [add_mul, Finset.sum_add_distrib, hf q, hs q]
      ring
    · rintro ⟨f, hf⟩
      refine ⟨fun j => f j - (if j = i then 1 else 0), ?_⟩
      intro q
      simp only [sub_mul, Finset.sum_sub_distrib, hf q, hs q]
      ring
  refine ⟨r, by simp [r, hx], by simp [r, hy], ?_, ?_⟩
  · intro v
    dsimp [r]
    split_ifs <;> norm_num
  · funext i
    simp only [grad, Pi.zero_apply]
    dsimp [r]
    by_cases h : reach (G.tail i)
    · have h' := (hedge i).mp h
      simp [h, h']
    · have h' : ¬ reach (G.head i) := fun hh => h ((hedge i).mpr hh)
      simp [h, h']
