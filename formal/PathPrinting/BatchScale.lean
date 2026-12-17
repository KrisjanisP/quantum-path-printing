module

public import PathPrinting.BypassReading
public import PathPrinting.Decisions

@[expose] public section

namespace PathPrinting.Electrical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}

theorem scale_reading {R ε : ℝ} (hR : GraphFlow.IsResistance G x y R)
    (K : ℕ) (hit : ℕ → Bool) (est : ℕ → ℝ)
    (hcap : 2 * max 1 R ≤ (2 : ℝ)^K) (he : ε < 1/24)
    (ha : ∀ j ≤ firstIndex K hit,
      GraphFlow.Accurate G x y ((2 : ℝ)^j) ε (est j))
    (hs : ∀ j ≤ firstIndex K hit, hit j = true ↔ 1/2 ≤ est j) :
    hit (firstIndex K hit) = true ∧
      max 1 R / 2 ≤ firstSmall K hit ∧
      firstSmall K hit ≤ 4 * max 1 R := by
  have hr : 0 < R := hR.1
  have hlarge (j : ℕ) (hj : j ≤ firstIndex K hit)
      (hp : 2 * R ≤ (2 : ℝ)^j) : hit j = true := by
    have hd : 0 < (2 : ℝ)^j + R := by positivity
    have hs' : (2 : ℝ)/3 ≤ (2 : ℝ)^j / ((2 : ℝ)^j + R) := by
      apply (le_div_iff₀ hd).2
      linarith
    apply (hs j hj).2
    have hacc := (abs_le.mp ((ha j hj).1 R hR)).1
    linarith
  have hh : hit (firstIndex K hit) = true := by
    rcases firstIndex_hit_or_default K hit with h | h
    · exact h
    · apply hlarge
      · exact le_rfl
      · rw [h]
        linarith [le_max_right (1 : ℝ) R]
  have hlow : max 1 R / 2 ≤ firstSmall K hit := by
    have hb := (firstSmall_bounds K hit).1
    have hp : (0 : ℝ) < (2 : ℝ)^firstIndex K hit := by positivity
    have hd : 0 < (2 : ℝ)^firstIndex K hit + R := by positivity
    have ht := (hs _ le_rfl).1 hh
    have hacc := (abs_le.mp ((ha _ le_rfl).1 R hR)).2
    have hsig : (1 : ℝ)/3 ≤ (2 : ℝ)^firstIndex K hit /
        ((2 : ℝ)^firstIndex K hit + R) := by linarith
    have hc := (le_div_iff₀ hd).1 hsig
    have hmax : max 1 R ≤ 2 * firstSmall K hit := by
      apply max_le <;> change _ ≤ 2 * (2 : ℝ)^firstIndex K hit
      · change 1 ≤ (2 : ℝ)^firstIndex K hit at hb
        linarith
      · linarith
    linarith
  have hu : firstSmall K hit ≤ 4 * max 1 R := by
    cases hj : firstIndex K hit with
    | zero =>
        simp only [firstSmall, hj, pow_zero]
        linarith [le_max_left (1 : ℝ) R]
    | succ n =>
        have hn : n < firstIndex K hit := by omega
        have hm := firstIndex_previous K hit hn
        have hnot : ¬ 2 * R ≤ (2 : ℝ)^n := by
          intro h
          have := hlarge n (Nat.le_of_lt hn) h
          simp_all
        change (2 : ℝ)^firstIndex K hit ≤ _
        rw [hj, pow_succ]
        linarith [le_max_right (1 : ℝ) R]
  exact ⟨hh, hlow, hu⟩

theorem main_scale {d γ r h : ℝ} (hd : 1 ≤ d) (hg : 0 < γ)
    (hrl : γ*d ≤ r) (hru : r ≤ d)
    (hl : max 1 r / 2 ≤ h) (hu : h ≤ 4 * max 1 r) :
    d ≤ 4*h/γ ∧ 4*h/γ ≤ 16*d/γ := by
  have hmax : max 1 r ≤ d := max_le hd hru
  have hmax' : γ*d ≤ max 1 r := hrl.trans (le_max_right _ _)
  constructor
  · apply (le_div_iff₀ hg).2
    nlinarith
  · apply (div_le_div_iff_of_pos_right hg).2
    linarith

theorem inverse_ratio {H R a ε : ℝ} (hH : 0 < H) (hR : 0 ≤ R)
    (hRH : R ≤ H) (ha : |a - H/(H+R)| ≤ ε) :
    |1/(min 1 (max (1/2) a)) - 1 - R/H| ≤ 4*ε := by
  exact (PathPrinting.Decisions.clamped_reciprocal H R a hH hR hRH).trans
    (mul_le_mul_of_nonneg_left ha (by norm_num))

end PathPrinting.Electrical
