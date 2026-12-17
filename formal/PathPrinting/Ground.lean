module

public import PathPrinting.Signal
public import PathPrinting.Clipping
public import PathPrinting.Existence

@[expose] public section
noncomputable section
namespace PathPrinting.Signal
open scoped BigOperators
variable {V E : Type*} [Fintype V] [Fintype E]

/-- A clipped electric potential yields the bounded, normalized ground state.
The statement also covers coinciding terminals and zero resistance. -/
theorem ground_connected (G : Flow.Net V E) (x y : V) (c : V → ℝ)
    (h : ℝ) (F : E → ℝ) (hh : 0 < h) (hF : Flow.Electric G x y F) :
    ∃ r : V → ℝ, Stationary G x y (h/2) r ∧ (∀ v, |r v| ≤ 1) ∧
      cost G x y c (h/2) 0 (-1) r / 2 = h/(h+Flow.energy F) ∧
      (∀ e, Flow.grad G r e = 2/(h+Flow.energy F) * F e) ∧
      r x = Flow.energy F/(h+Flow.energy F) ∧
      r y = -Flow.energy F/(h+Flow.energy F) := by
  obtain ⟨p, hp⟩ := hF.2
  obtain ⟨u, huF, hub, hux, huy⟩ := Flow.exists_clipped_potential hF.1 hp
  have hR : u x - u y = Flow.energy F := by
    rw [hux, huy]
    exact Flow.potential_diff_eq_energy hF.1 (fun i => Or.inr (congrFun hp i))
  have hR0 := Flow.energy_nonneg F
  have hd : 0 < h + Flow.energy F := by linarith
  have hdne : h + Flow.energy F ≠ 0 := ne_of_gt hd
  let r : V → ℝ := fun v => (2*u v-u x-u y)/(h+Flow.energy F)
  have hx : r x = Flow.energy F/(h+Flow.energy F) := by
    dsimp [r]
    congr 1
    linarith
  have hy : r y = -Flow.energy F/(h+Flow.energy F) := by
    dsimp [r]
    congr 1
    linarith
  have hgrad (e : E) : Flow.grad G r e = 2/(h+Flow.energy F) * F e := by
    have hf := congrFun huF e
    dsimp [Flow.grad, r] at *
    rw [hf]
    field_simp
    ring
  have hstat : Stationary G x y (h/2) r := by
    intro q
    have hsum : (∑ i, Flow.grad G r i * Flow.grad G q i) =
        2/(h+Flow.energy F) * (q x - q y) := by
      simp_rw [hgrad, mul_assoc]
      rw [← Finset.mul_sum, hF.1 q]
    rw [hx, hy, hsum]
    field_simp
    ring
  have hbound (v : V) : |r v| ≤ 1 := by
    apply abs_le.mpr
    have hb := hub v
    rw [← hux, ← huy] at hb
    dsimp [r]
    constructor
    · apply (le_div_iff₀ hd).2
      nlinarith
    · apply (div_le_iff₀ hd).2
      nlinarith
  have henergy : Flow.energy (Flow.grad G r) =
      (2/(h+Flow.energy F))^2 * Flow.energy F := by
    change (∑ i, (Flow.grad G r i)^2) =
      (2/(h+Flow.energy F))^2 * (∑ i, (F i)^2)
    simp_rw [hgrad, mul_pow]
    rw [Finset.mul_sum]
  refine ⟨r, hstat, hbound, ?_, hgrad, hx, hy⟩
  simp only [cost, zero_mul, add_zero, hx, hy, henergy]
  field_simp
  ring

/-- Infeasible unit demand has a zero-cost bounded ground state. -/
theorem ground_disconnected (G : Flow.Net V E) (x y : V) (c : V → ℝ)
    (k : ℝ) (hn : ¬ ∃ F, Flow.UnitFlow G x y F) :
    ∃ r : V → ℝ, Stationary G x y k r ∧ (∀ v, |r v| ≤ 1) ∧
      cost G x y c k 0 (-1) r / 2 = 0 ∧ Flow.grad G r = 0 ∧
      r x = 1 ∧ r y = -1 := by
  obtain ⟨r, hx, hy, hb, hg⟩ := Flow.exists_separator_of_no_unitFlow hn
  have hs : Stationary G x y k r := by
    intro q
    simp [hx, hy, hg]
  refine ⟨r, hs, hb, ?_, hg, hx, hy⟩
  simp [cost, hx, hy, hg, Flow.energy]

/-- Signal bound with the explicit electric-resistance baseline. -/
theorem signal_connected (G : Flow.Net V E) (x y : V) (c : V → ℝ)
    (h τ : ℝ) (F : E → ℝ) (f g : V → ℝ) (hh : 0 < h)
    (hF : Flow.Electric G x y F) (hτ : 0 ≤ τ) (hc : ∀ i, 0 ≤ c i)
    (hmin : ∀ z, cost G x y c (h/2) τ (-1) f ≤ cost G x y c (h/2) τ (-1) z) :
    0 ≤ cost G x y c (h/2) τ (-1) f / 2 - h/(h+Flow.energy F) ∧
      cost G x y c (h/2) τ (-1) f / 2 - h/(h+Flow.energy F) ≤
        cost G x y c (h/2) τ 1 g / 2 := by
  obtain ⟨r, hs, hb, hv, _⟩ := ground_connected G x y c h F hh hF
  have hsand := signal_bounds G x y c (h/2) τ r f g (by positivity) hτ hc hs hb hmin
  simpa only [hv] using hsand

/-- Signal bound with zero baseline when no unit flow exists. -/
theorem signal_disconnected (G : Flow.Net V E) (x y : V) (c : V → ℝ)
    (k τ : ℝ) (f g : V → ℝ) (hk : 0 ≤ k) (hτ : 0 ≤ τ)
    (hc : ∀ i, 0 ≤ c i) (hn : ¬ ∃ F, Flow.UnitFlow G x y F)
    (hmin : ∀ z, cost G x y c k τ (-1) f ≤ cost G x y c k τ (-1) z) :
    0 ≤ cost G x y c k τ (-1) f / 2 ∧
      cost G x y c k τ (-1) f / 2 ≤ cost G x y c k τ 1 g / 2 := by
  obtain ⟨r, hs, hb, hv, _⟩ := ground_disconnected G x y c k hn
  have hsand := signal_bounds G x y c k τ r f g hk hτ hc hs hb hmin
  simpa only [hv, sub_zero] using hsand
