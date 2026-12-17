module

public import PathPrinting.Ramp

@[expose] public section
noncomputable section
namespace PathPrinting.Flow
open scoped BigOperators

variable {V E : Type*} [Fintype E] {N : Net V E} {K : ℝ}
  {X Y : Set V} {x y : V}

theorem Ramp.base (g : Gap N x y) (C : Finset E) (X Y : Set V) (hK : 0 ≤ K) :
    ∃ d : Ramp N C K X Y x y 0, d.T = g.drop ∧ d.p = g.p := by
  have hg : 0 ≤ g.drop := le_trans (g.bounds x).1 (g.bounds x).2
  refine ⟨{
    T := g.drop
    front := g.drop
    p := g.p
    near := fun a b => (g.p a - g.p b)^2
    far := fun _ _ => 0
    hT := hg
    hfront := hg
    start := g.start
    stop := g.stop
    bounds := fun a _ => g.bounds a
    near_sq := PseudoSq.drop g.p
    far_sq := PseudoSq.zero
    pair := by intros; simp
    incoming := by
      intro a ha b hb
      have := (g.bounds b).1
      linarith
    near_cost := ?_
    far_cost := ?_
  }, rfl, rfl⟩
  · unfold traceCost
    have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
      (fun e _ _ => sq_nonneg (grad N g.p e))
    change (∑ e ∈ C, (grad N g.p e)^2) ≤ g.drop - 0
    rw [← g.cost]
    simpa [energy] using h
  · simp only [traceCost, Finset.sum_const_zero]
    nlinarith

theorem Ramp.energy_bound [Fintype V] [DecidableEq E] (S : Finset E)
    (d : Ramp N Sᶜ K X Y x y (S.card : ℝ)) (hK : 0 ≤ K)
    (hx : x ∈ Y) (hy : y ∈ Y)
    (he : ∀ e ∈ S, N.tail e ∈ Y ∧ N.head e ∈ Y ∧ (grad N d.p e)^2 = 1)
    {F : E → ℝ} (hf : UnitFlow N x y F) :
    d.T^2 ≤ energy F * (d.T + 2*d.T^2*K) := by
  obtain ⟨f, hfY, hfbound⟩ :=
    (d.near_sq.add (d.far_sq.scale d.T d.hT)).extend Y ⟨x, hx⟩ d.p d.pair
  have hmarked : (∑ e ∈ S, (grad N f e)^2) = S.card := by
    calc
      _ = ∑ _e ∈ S, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro e heS
        obtain ⟨ht, hh, hv⟩ := he e heS
        simpa [grad, hfY _ ht, hfY _ hh] using hv
      _ = S.card := by simp
  have hrest : (∑ e ∈ Sᶜ, (grad N f e)^2) ≤
      traceCost N Sᶜ d.near + d.T * traceCost N Sᶜ d.far := by
    unfold traceCost
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    exact hfbound (N.tail e) (N.head e)
  have hcost : energy (grad N f) ≤ d.T + 2*d.T^2*K := by
    unfold energy
    rw [← Finset.sum_add_sum_compl S, hmarked]
    have hfarcost := mul_le_mul_of_nonneg_left d.far_cost d.hT
    have hfront := mul_nonneg (mul_nonneg d.hT d.hfront) hK
    nlinarith [d.near_cost]
  have hc := voltage_cauchy hf f
  rw [hfY x hx, hfY y hy, d.start, d.stop, sub_zero] at hc
  exact le_trans hc (mul_le_mul_of_nonneg_left hcost (energy_nonneg F))

end PathPrinting.Flow
