module

public import PathPrinting.Pinned
public import PathPrinting.Promise
public import PathPrinting.Deficits
public import PathPrinting.BallScore

@[expose] public section
namespace PathPrinting.Blocks

open SimpleGraph PathEnergy Locality GraphFlow
open scoped BigOperators GraphFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y a b : V}
  {f : V → ℝ} {R r : ℝ}

theorem electric_of_resistance (N : Flow.Net V G.edgeSet) (hN : IsOrientation G N)
    (hs : IsResistance G x y R) :
    ∃ J : G.edgeSet → ℝ, Flow.Electric N x y J ∧ Flow.energy J = R := by
  have hxy : G.Reachable x y := by
    by_contra hn
    have h := hs.2.2 (R+1) (resistanceGE_unreachable hn (by linarith [hs.1]))
    linarith
  obtain ⟨w, hw, _⟩ := hxy.exists_path_of_dist
  obtain ⟨J, hJ, _⟩ := exists_electric_le_path G N hN w hw
  have hs' := electric_resistance N hN hs.2.1.distinct hJ
  exact ⟨J, hJ, le_antisymm (hs.2.2 _ hs'.2.1) (hs'.2.2 _ hs.2.1)⟩

theorem pinned_gradient (hf : PinnedMin G {x,y} f) (fx : f x = 1) (fy : f y = 0)
    (hR : IsResistance G x y R) (N : Flow.Net V G.edgeSet) (hN : IsOrientation G N) :
    ∃ F, Flow.Electric N x y F ∧ Flow.energy F = R ∧
      F = Flow.grad N (fun v => R * f v) := by
  classical
  obtain ⟨F, hF, hEF⟩ := electric_of_resistance N hN hR
  have hbudget : R * energy G f ≤ 1 := by
    obtain ⟨u, hu, he⟩ := hR.2.1
    have hshift : energy G (fun v => u v - u y) = energy G u := by
      unfold energy
      apply Finset.sum_congr rfl
      intro e _
      induction e using Sym2.ind with | _ c d =>
        simp only [dropSq_mk]
        ring
    have hmin := hf (fun v => u v - u y) (by
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · exact hu.trans fx.symm
      · simp [fy])
    rw [hshift] at hmin
    exact (mul_le_mul_of_nonneg_left hmin hR.1.le).trans he
  let g : V → ℝ := fun v => R * f v
  have hscale (e : G.edgeSet) : Flow.grad N g e = R * Flow.grad N f e := by
    simp only [g, Flow.grad]
    ring
  have hcross : ∑ e, F e * Flow.grad N f e = 1 := by
    simpa [fx, fy] using hF.1 f
  have hexpand : Flow.energy (fun e => F e - Flow.grad N g e) =
      Flow.energy F - 2*R * (∑ e, F e * Flow.grad N f e) + R^2 * energy G f := by
    rw [← grad_energy G N hN f]
    unfold Flow.energy
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    simp only [hscale]
    ring
  have hzero : Flow.energy (fun e => F e - Flow.grad N g e) = 0 := by
    rw [hEF, hcross] at hexpand
    have hle := mul_le_mul_of_nonneg_left hbudget hR.1.le
    have hnon := Flow.energy_nonneg (fun e => F e - Flow.grad N g e)
    nlinarith only [hexpand, hle, hnon]
  refine ⟨F,hF,hEF,?_⟩
  funext e
  exact sub_eq_zero.mp (((Finset.sum_sq_eq_zero_iff _ _).mp hzero) e (Finset.mem_univ e))

/-- The scaled drop of a pinned minimizer is bounded by the resistance
between the vertices where the drop is measured. -/
theorem drop_le_resistance (hf : PinnedMin G {x,y} f) (fx : f x = 1) (fy : f y = 0)
    (hR : IsResistance G x y R) (hr : IsResistance G a b r) : (f a - f b)*R ≤ r := by
  obtain ⟨N, hN⟩ := exists_orientation G
  obtain ⟨F,hF,_,hgrad⟩ := pinned_gradient hf fx fy hR N hN
  obtain ⟨A,hA,hEA⟩ := electric_of_resistance N hN hr
  let g : V → ℝ := fun v => R * f v
  calc
    (f a - f b)*R = g a - g b := by dsimp [g]; ring
    _ ≤ Flow.energy A := voltage_le_subflow_energy N hF g hgrad hA
    _ = r := hEA

end PathPrinting.Blocks
