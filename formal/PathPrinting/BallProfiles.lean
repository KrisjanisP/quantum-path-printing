module

public import PathPrinting.BallEstimate
public import PathPrinting.BallShort
public import PathPrinting.Profiles

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph GraphFlow Locality
open scoped GraphFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {s t x y : V}
  {i j b A : ℕ} {p : G.Walk s t} {α γ : ℝ}

/-- No deletion or flow data are required from the caller beyond the
two promises on the original graph and the hidden shortest path. -/
theorem Promise.representatives (H : Promise p b A α)
    (hj : j ≤ p.length) (hl : minimumLength b α ≤ j-i)
    (hx : near G (p.getVert i) (boundaryRadius b) x)
    (hy : near G (p.getVert j) (boundaryRadius b) y)
    (hγ : γ ≤ threshold b A α) :
    ∃ r, IsResistance G x y r ∧ γ*((j-i : ℕ):ℝ) ≤ r ∧
      r ≤ (1+α/4)*((j-i : ℕ):ℝ) := by
  obtain ⟨N,hN⟩ := exists_orientation G
  obtain ⟨hxy,hr,_⟩ := H.separated hj hl hx hy
  obtain ⟨w,hw,_⟩ := hr.exists_path_of_dist
  obtain ⟨F,hF,_⟩ := exists_electric_le_path G N hN w hw
  exact ⟨_,electric_resistance N hN hxy hF,
    (mul_le_mul_of_nonneg_right (hγ.trans (min_le_left _ _)) (Nat.cast_nonneg _)).trans
      (H.middle_energy hj hl hx hy hN hF).2,H.original_energy hj hl hx hy hN hF⟩

/-- Short subwalks use just the unit voltage at their first vertex.
Long ones use the middle balls for that subwalk. -/
theorem Promise.resists (H : Promise p b A α) (hγ : γ ≤ threshold b A α) : Resists p γ := by
  intro x y w hw hpos
  obtain ⟨i,j,hij,hj,rfl,rfl,hl⟩ := subwalk_indices p w hw
  rw [hl]
  by_cases h : minimumLength b α ≤ j-i
  · exact (H.representatives hj h (x := p.getVert i) (y := p.getVert j)
      ⟨.rfl,by simp⟩ ⟨.rfl,by simp⟩ hγ).imp fun _ h => ⟨h.1,h.2.1⟩
  have hxy : p.getVert i ≠ p.getVert j := by
    have hd := length_eq_dist_of_subwalk H.shortest hw
    exact (dist_ne_zero_iff_ne_and_reachable.mp (hd ▸ hpos.ne')).1
  obtain ⟨N,hN⟩ := exists_orientation G
  obtain ⟨F,hF,_⟩ := exists_electric_le_path G N hN w
    (w.isPath_of_length_eq_dist (length_eq_dist_of_subwalk H.shortest hw))
  have hr := electric_resistance N hN hxy hF
  have hA : 0 < A := H.radius.trans H.bound
  have hv := H.volume_le (hij.trans hj) (r := 1) ((Nat.le_add_left _ _).trans H.radius_le)
  have hb := hr.2.2 _ (short_resistance hxy hA hv)
  have ht : 0 < minimumLength b α := by omega
  refine ⟨_,hr,le_trans ?_ hb⟩
  have hc : γ ≤ 1 / ((A:ℝ) * minimumLength b α) := hγ.trans (min_le_right _ _)
  calc
    _ ≤ (1/((A:ℝ)*minimumLength b α))*minimumLength b α :=
      mul_le_mul hc (Nat.cast_le.mpr (le_of_not_ge h)) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by field_simp

section
variable {W : Type} [Fintype W] {H : SimpleGraph W} {u v : W} {q : H.Walk u v}

/-- A single dyadic rate works for every subwalk and for all profile
parameters, before requesting a disjoint family or supplying capacities. -/
theorem Promise.profiles (hp : Promise q b A α) :
    ∃ k : ℕ, let η := (1/2:ℝ)^k
             η ≤ threshold b A α ∧ threshold b A α < 2*η ∧ Resists q η ∧
             ∀ U σ : ℝ, 1 ≤ U → 0 < σ → σ ≤ 1 → ∃ f, Profiles q U σ η f := by
  have hA : 0 < A := hp.radius.trans hp.bound
  obtain ⟨k,hk,hk',_⟩ := dyadic_rate hp.pos hp.small hA b
  have hr := hp.resists hk
  have h1 := hk.trans (threshold_bounds hp.pos hp.small hA b).2
  exact ⟨k,hk,hk',hr,fun _ _ hU hσ hσ' => path_profiles q
    (q.isPath_of_length_eq_dist hp.shortest) hr (by positivity) h1 hU hσ hσ'⟩

end
end PathPrinting.Balls
