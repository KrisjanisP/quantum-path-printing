module

public import PathPrinting.BallSchedule

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Locality SimpleGraph GraphFlow

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t x y v : V}
  {p : G.Walk s t} {b A : ℕ} {α : ℝ} {I : Span p.length}

theorem Window.pins (W : Window p b A α I.left I.right x y) (P : Settings) :
    ClockReuse.Ball G (p.getVert I.left) x (P.radius b α*I.len) ∧
      ClockReuse.Ball G (p.getVert I.left) y (P.radius b α*I.len) := by
  have hl : (1 : ℝ) ≤ I.len := by exact_mod_cast I.pos
  have hg := P.pos
  have hr : 1 + (boundaryRadius b : ℝ) ≤ P.radius b α := by
    unfold Settings.radius
    have : 0 ≤ 512 / P.γ := by positivity
    have : (0 : ℝ) ≤ minimumLength b α := by positivity
    have : (0 : ℝ) ≤ boundaryRadius b := by positivity
    linarith
  have hb : (0 : ℝ) ≤ boundaryRadius b := by positivity
  have hrad : (boundaryRadius b : ℝ) ≤ P.radius b α * I.len := by nlinarith
  have hrad' : (I.len : ℝ) + boundaryRadius b ≤ P.radius b α * I.len := by nlinarith
  obtain ⟨w,_,hw⟩ := segment_exists p I.lt.le W.right
  have hn : near G (p.getVert I.left) I.len (p.getVert I.right) :=
    ⟨w.reachable, by simpa [Span.len, hw] using G.dist_le w⟩
  have hy := hn.trans W.rightNear
  constructor
  · exact clockBall_iff.mpr ⟨W.leftNear.1, (Nat.cast_le.mpr W.leftNear.2).trans hrad⟩
  · apply clockBall_iff.mpr
    refine ⟨hy.1, ?_⟩
    exact (by exact_mod_cast hy.2 : (G.dist (p.getVert I.left) y : ℝ) ≤
      (I.len : ℝ) + boundaryRadius b).trans hrad'

theorem Settings.scale_le (P : Settings) (b : ℕ) (α : ℝ) {d H : ℝ}
    (h : Scale P.γ d H) (hd : 0 ≤ d) : 16*H ≤ P.radius b α*d := by
  have hg := P.pos
  have hu := (le_div_iff₀ hg).mp h.upper
  have hr : 512 / P.γ ≤ P.radius b α := by
    unfold radius
    have : (0 : ℝ) ≤ minimumLength b α := by positivity
    have : (0 : ℝ) ≤ boundaryRadius b := by positivity
    linarith
  have hh : 16*H ≤ (512/P.γ)*d := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hg).mpr
    nlinarith
  exact hh.trans (mul_le_mul_of_nonneg_right hr hd)

theorem Settings.unit_le (P : Settings) (b : ℕ) (α : ℝ) {d : ℝ}
    (hd : 0 ≤ d) : 8*d ≤ P.radius b α*d := by
  have hg := P.pos
  have hs : P.γ ≤ 1 := by
    unfold γ
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hr : 8 ≤ P.radius b α := by
    unfold radius
    have hdiv : 512 ≤ 512 / P.γ := by
      apply (le_div_iff₀ hg).mpr
      nlinarith
    have : (0 : ℝ) ≤ minimumLength b α := by positivity
    have : (0 : ℝ) ≤ boundaryRadius b := by positivity
    linarith
  exact mul_le_mul_of_nonneg_right hr hd

theorem exploration_mass (P : Settings) {f : Span p.length → V → ℝ} {c : V → ℝ}
    (h : Profiles p (P.radius b α) (P.θ/4) P.γ f) (hc : ∀ v, 0 ≤ c v)
    (hv : near G (p.getVert I.left) (4*minimumLength b α+7*boundaryRadius b) v) :
    c v ≤ OnePin.normSq c (f I) := by
  classical
  have hl : (1 : ℝ) ≤ I.len := by exact_mod_cast I.pos
  have hg := P.pos
  have hr : (4*minimumLength b α+7*boundaryRadius b : ℝ) ≤ P.radius b α := by
    unfold Settings.radius
    have : 0 ≤ 512 / P.γ := by positivity
    linarith
  have hn : (0 : ℝ) ≤ 4*minimumLength b α+7*boundaryRadius b := by positivity
  have hf : f I v = 1 := h.ball I v (clockBall_iff.mpr ⟨hv.1, by
    have hd : (G.dist (p.getVert I.left) v : ℝ) ≤
        4*minimumLength b α+7*boundaryRadius b := by exact_mod_cast hv.2
    nlinarith⟩)
  have hsum : c v * (f I v)^2 ≤ OnePin.normSq c (f I) := by
    unfold OnePin.normSq
    apply Finset.single_le_sum (s := Finset.univ) (f := fun v => c v * (f I v)^2)
    · intro v _
      exact mul_nonneg (hc v) (sq_nonneg _)
    · simp
  simpa [hf] using hsum

end PathPrinting.Balls
