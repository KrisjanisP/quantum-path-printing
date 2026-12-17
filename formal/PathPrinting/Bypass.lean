module

public import PathPrinting.Deletion
public import PathPrinting.Voltage

@[expose] public section

noncomputable section
namespace PathPrinting.Flow
open scoped BigOperators
variable {V E : Type*} [Fintype E]

lemma deleted_active {G : Net V E} {x y : V} {e : E} {g : E → ℝ} {u : V → ℝ}
    (hg : Deleted G x y e g u) (i : E) : g i = 0 ∨ g i = grad G u i := by
  by_cases hi : i = e
  · subst i; exact Or.inl hg.2.1
  · exact Or.inr (hg.2.2 i hi)

lemma bypass_current_potential {G : Net V E} {x y : V} {e : E} {f g : E → ℝ} {p u : V → ℝ}
    (hf : UnitFlow G x y f) (hfp : f = grad G p)
    (hg : Deleted G (G.tail e) (G.head e) e g u) :
    (1 + energy g) * f e = u x - u y := by
  have h := bypass_pairing hg f
  rw [hfp, bypass_circulation hg p] at h
  rw [← hfp, hf u] at h
  linarith

lemma bypass_gap_lower {G : Net V E} {x y : V} {e : E} {f g : E → ℝ} {p u : V → ℝ}
    (hf : UnitFlow G x y f) (hfp : f = grad G p)
    (hg : Deleted G (G.tail e) (G.head e) e g u) :
    1 ≤ (1 + energy g) * (1 - f e) := by
  have hd := reroute_deleted hf hfp hg
  have hcon : ∀ i, reroute f e g i ≠ 0 → g i = grad G u i := by
    intro i hi
    by_cases h : i = e
    · subst i; exact (hi hd.2.1).elim
    · exact hg.2.2 i h
  have hbound := potential_abs_le hg.1 hd.1 (deleted_active hg) hcon
  have hpot := bypass_current_potential hf hfp hg
  have he := deleted_energy hg
  have := le_abs_self (u x - u y)
  nlinarith

lemma bypass_lower {G : Net V E} {x y : V} {e : E} {f g t : E → ℝ} {p u : V → ℝ}
    (hf : UnitFlow G x y f) (hfp : f = grad G p)
    (hg : Deleted G (G.tail e) (G.head e) e g u)
    (ht : UnitFlow G x y t) (hte : t e = 1) :
    1 / (1 + energy g) ≤ energy t - energy f := by
  have ha : 0 < 1 + energy g := by have := energy_nonneg g; linarith
  have hb := bypass_gap_lower hf hfp hg
  have hc := bypass_deficit hf hfp hg ht hte
  have hs : 1 ≤ ((1 + energy g) * (1 - f e))^2 := by nlinarith
  apply (div_le_iff₀ ha).2
  nlinarith

lemma bypass_abs_le_one {G : Net V E} {e : E} {g : E → ℝ} {u : V → ℝ}
    (hg : Deleted G (G.tail e) (G.head e) e g u) (i : E) :
    |bypass e g i| ≤ 1 := by
  classical
  by_cases hi : i = e
  · subst i; simp [bypass]
  · simpa [bypass, hi] using current_abs_le_one hg.1 (deleted_active hg) i

lemma bypass_upper {G : Net V E} {x y : V} {e : E} {f g t : E → ℝ} {p u : V → ℝ}
    (hf : UnitFlow G x y f) (hfp : f = grad G p)
    (hg : Deleted G (G.tail e) (G.head e) e g u)
    (ht : UnitFlow G x y t) (hte : t e = 1)
    (hternary : ∀ i, t i = 0 ∨ t i = 1 ∨ t i = -1) :
    1 + energy g ≤ energy (reroute f e g) + energy t := by
  have hd := reroute_deleted hf hfp hg
  have hcon : ∀ i, g i ≠ 0 → reroute f e g i = grad G (fun v => p v + f e * u v) i := by
    intro i hi
    by_cases h : i = e
    · subst i; exact (hi hg.2.1).elim
    · exact hd.2.2 i h
  have hp := potential_abs_le hd.1 hg.1 (deleted_active hd) hcon
  have he := deleted_energy hd
  have hdrop := reroute_drop hfp hg
  dsimp [grad] at hdrop
  have hdrop_le : (1 + energy g) * f e ≤ energy (reroute f e g) := by
    have := le_abs_self (grad G (fun v => p v + f e * u v) e)
    dsimp [grad] at this
    linarith
  have hpair : ∑ i, bypass e g i * t i = (1 + energy g) * (1 - f e) := by
    rw [bypass_pairing hg t, ht u, hte]
    have hp := bypass_current_potential hf hfp hg
    linarith
  have hsum : (∑ i, bypass e g i * t i) ≤ energy t := by
    unfold energy
    apply Finset.sum_le_sum
    intro i _
    have hb := abs_le.mp (bypass_abs_le_one hg i)
    rcases hternary i with h | h | h <;> rw [h] <;> nlinarith
  rw [hpair] at hsum
  linarith

lemma marked_bypass_upper {G : Net V E} {x y : V} {e : E} {f g t : E → ℝ} {p u : V → ℝ}
    (hf : UnitFlow G x y f) (hfp : f = grad G p)
    (hg : Deleted G (G.tail e) (G.head e) e g u)
    (hm : Mark G x y t e) :
    energy t - energy f ≤ 1 + energy g := by
  have hd := reroute_deleted hf hfp hg
  have hmark := hm _ hd.1 hd.2.1
  rw [reroute_energy hf hfp hg] at hmark
  have hc := abs_le.mp (electric_current_abs_le_one ⟨hf, ⟨p, hfp⟩⟩ e)
  have hs : (f e)^2 ≤ 1 := by nlinarith
  have ha : 0 ≤ 1 + energy g := by have := energy_nonneg g; linarith
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hs)]

lemma bridge_current {G : Net V E} {x y : V} {e : E} {f t : E → ℝ}
    (hf : UnitFlow G x y f) (ht : UnitFlow G x y t) (hte : t e = 1)
    (hbridge : ∀ z, UnitFlow G x y z → z e = 0 → False) : f e = 1 := by
  by_contra hne
  have hd : 1 - f e ≠ 0 := by
    intro h
    apply hne
    linarith
  let c : ℝ := f e / (1 - f e)
  let z : E → ℝ := fun i => f i + c * (f i - t i)
  have hz : UnitFlow G x y z := by
    intro p
    change (∑ i, (f i + c * (f i - t i)) * grad G p i) = _
    calc
      _ = (∑ i, f i * grad G p i) + c * ((∑ i, f i * grad G p i) - (∑ i, t i * grad G p i)) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hf p, ht p]; ring
  have hze : z e = 0 := by
    dsimp [z, c]
    rw [hte]
    field_simp
    ring
  exact hbridge z hz hze
