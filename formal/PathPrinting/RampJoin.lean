module

public import PathPrinting.Ramp

@[expose] public section
noncomputable section
namespace PathPrinting.Flow
open scoped BigOperators

variable {V E : Type*} [Fintype E]
variable {N : Net V E} {C : Finset E} {K m : ℝ} {X L R : Set V} {x u v y : V}

theorem Ramp.join (g : Gap N x u) (d : Ramp N C K (X ∪ L) R v y m)
    (hK : 0 ≤ K) (hx : x ∈ L) (hy : y ∈ R) (hd : Disjoint L R)
    (w : V → ℝ) (hw : ∀ a ∈ X ∪ L, ∀ b ∈ R, 1/4 ≤ w a - w b)
    (hc : 16 * traceCost N C (fun a b => (w a - w b)^2) ≤ K) :
    ∃ t : Ramp N C K X (L ∪ R) x y (1+m),
      t.T = g.drop+1+d.T ∧ (∀ a ∈ L, t.p a = g.p a + 1 + d.T) ∧
      (∀ b ∈ R, t.p b = d.p b) := by
  classical
  let T := g.drop + 1 + d.T
  let A := g.drop + 1 + d.front
  let p : V → ℝ := fun a => if a ∈ L then g.p a + 1 + d.T else d.p a
  let near : V → V → ℝ := fun a b => (g.p a - g.p b)^2 + d.near a b
  let far : V → V → ℝ := fun a b => 16 * A * (w a - w b)^2 + d.far a b
  have hg : 0 ≤ g.drop := le_trans (g.bounds x).1 (g.bounds x).2
  have hA : 0 ≤ A := by dsimp [A]; linarith [d.hfront]
  have hT : 0 ≤ T := by dsimp [T]; linarith [d.hT]
  have hnot (a : V) (ha : a ∈ R) : a ∉ L := by
    exact fun h => Set.disjoint_left.mp hd h ha
  have hpL (a : V) (ha : a ∈ L) : p a = g.p a + 1 + d.T := by simp [p, ha]
  have hpR (a : V) (ha : a ∈ R) : p a = d.p a := by simp [p, hnot a ha]
  have hnear : PseudoSq near := (PseudoSq.drop g.p).add d.near_sq
  have hfar : PseudoSq far := ((PseudoSq.drop w).scale (16*A) (by positivity)).add d.far_sq
  have hcross (a : V) (ha : a ∈ L) (b : V) (hb : b ∈ R) :
      (p a - p b)^2 ≤ near a b + T * far a b := by
    have hbnd := d.bounds b hb
    have hga := g.bounds a
    have hi := d.incoming a (Or.inr ha) b hb
    have hw' := hw a (Or.inr ha) b hb
    have hs : 1 ≤ 16 * (w a - w b)^2 := by nlinarith [sq_nonneg (w a - w b - 1/4)]
    have ha' : A ≤ 16 * A * (w a - w b)^2 := by nlinarith [mul_nonneg hA (sub_nonneg.mpr hs)]
    have hf : 0 ≤ d.far a b := d.far_sq.1 a b
    have hdiff : 0 ≤ p a - p b := by rw [hpL a ha, hpR b hb]; linarith
    have hdiffT : p a - p b ≤ T := by rw [hpL a ha, hpR b hb]; dsimp [T]; linarith
    have hdiffF : p a - p b ≤ far a b := by
      rw [hpL a ha, hpR b hb]
      dsimp [far, A] at *
      linarith
    have hn : 0 ≤ near a b := hnear.1 a b
    have hff : 0 ≤ far a b := hfar.1 a b
    have hm := mul_le_mul hdiffT hdiffF hdiff hT
    nlinarith
  have hnear_cost : traceCost N C near ≤ T - (1+m) := by
    have hsub : traceCost N C (fun a b => (g.p a - g.p b)^2) ≤ energy (grad N g.p) := by
      unfold traceCost energy grad
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
      intro e _ _
      exact sq_nonneg _
    have heq : traceCost N C near = traceCost N C (fun a b => (g.p a - g.p b)^2) + traceCost N C d.near := by
      simp [traceCost, near, Finset.sum_add_distrib]
    rw [heq]
    dsimp [T]
    linarith [g.cost, d.near_cost]
  have hfar_cost : traceCost N C far ≤ (2*T - g.drop)*K := by
    have heq : traceCost N C far = (16*A) * traceCost N C (fun a b => (w a-w b)^2) + traceCost N C d.far := by
      simp [traceCost, far, Finset.sum_add_distrib, Finset.mul_sum]
    rw [heq]
    have hh := mul_le_mul_of_nonneg_left hc hA
    dsimp [T, A] at *
    nlinarith [d.far_cost, mul_nonneg hK d.hT]
  let t : Ramp N C K X (L ∪ R) x y (1+m) := {
    T := T
    front := g.drop
    p := p
    near := near
    far := far
    hT := hT
    hfront := hg
    start := by rw [hpL x hx, g.start]
    stop := by rw [hpR y hy, d.stop]
    bounds := by
      intro a ha
      rcases ha with ha | ha
      · rw [hpL a ha]; dsimp [T]; constructor <;> linarith [g.bounds a, d.hT]
      · rw [hpR a ha]; dsimp [T]; constructor <;> linarith [d.bounds a ha]
    near_sq := hnear
    far_sq := hfar
    pair := by
      intro a ha b hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · rw [hpL a ha, hpL b hb]
        have hn := d.near_sq.1 a b
        have hf := mul_nonneg hT (hfar.1 a b)
        dsimp [near]
        nlinarith
      · exact hcross a ha b hb
      · have h := hcross b hb a ha
        rw [hnear.2.2.1 b a, hfar.2.2.1 b a] at h
        nlinarith
      · rw [hpR a ha, hpR b hb]
        have hp := d.pair a ha b hb
        have ht : d.T ≤ T := by dsimp [T]; linarith
        have hf := mul_le_mul_of_nonneg_right ht (d.far_sq.1 a b)
        have hp' : 0 ≤ 16*A*(w a-w b)^2 := by positivity
        dsimp [near, far]
        nlinarith [sq_nonneg (g.p a-g.p b), mul_nonneg hT hp']
    incoming := by
      intro a ha b hb
      rcases hb with hb | hb
      · rw [hpL b hb]; dsimp [T]
        have hf := hfar.1 a b
        linarith [g.bounds b]
      · rw [hpR b hb]
        have hi := d.incoming a (Or.inl ha) b hb
        have hw' := hw a (Or.inl ha) b hb
        have hs : 1 ≤ 16 * (w a - w b)^2 := by nlinarith [sq_nonneg (w a - w b - 1/4)]
        have ha' : A ≤ 16 * A * (w a - w b)^2 := by nlinarith [mul_nonneg hA (sub_nonneg.mpr hs)]
        dsimp [T, far, A] at *
        linarith
    near_cost := hnear_cost
    far_cost := hfar_cost }
  exact ⟨t, rfl, hpL, hpR⟩

end PathPrinting.Flow
