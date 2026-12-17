module

public import PathPrinting.Flow
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

noncomputable section
namespace PathPrinting.Flow
open scoped BigOperators
variable {V E : Type*} [Fintype E]

def Deleted (G : Net V E) (x y : V) (e : E) (g : E → ℝ) (u : V → ℝ) :=
  UnitFlow G x y g ∧ g e = 0 ∧ ∀ i, i ≠ e → g i = grad G u i

lemma deleted_pairing {G : Net V E} {x y : V} {e : E} {g : E → ℝ} {u : V → ℝ}
    (hg : Deleted G x y e g u) (h : E → ℝ) (he : h e = 0) :
    ∑ i, h i * g i = ∑ i, h i * grad G u i := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = e
  · subst i; simp [he]
  · rw [hg.2.2 i hi]

lemma deleted_energy {G : Net V E} {x y : V} {e : E} {g : E → ℝ} {u : V → ℝ}
    (hg : Deleted G x y e g u) : energy g = u x - u y := by
  calc
    energy g = ∑ i, g i * g i := by simp [energy, pow_two]
    _ = ∑ i, g i * grad G u i := deleted_pairing hg g hg.2.1
    _ = u x - u y := hg.1 u

lemma deleted_residual {G : Net V E} {x y : V} {e : E} {g h : E → ℝ} {u : V → ℝ}
    (hg : Deleted G x y e g u) (hh : UnitFlow G x y h) (he : h e = 0) :
    energy h = energy g + energy (fun i => h i - g i) := by
  have hcross : ∑ i, (h i - g i) * g i = 0 := by
    rw [deleted_pairing hg _ (by simp [he, hg.2.1])]
    simp only [sub_mul, Finset.sum_sub_distrib, hh u, hg.1 u, sub_self]
  unfold energy
  rw [← Finset.sum_add_distrib]
  have heq : ∑ i, (h i ^ 2 - (g i ^ 2 + (h i - g i) ^ 2)) = 0 := by
    calc
      _ = 2 * ∑ i, (h i - g i) * g i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hcross]; ring
  rw [Finset.sum_sub_distrib] at heq
  linarith

lemma deleted_unique {G : Net V E} {x y : V} {e : E} {g h : E → ℝ} {u : V → ℝ}
    (hg : Deleted G x y e g u) (hh : UnitFlow G x y h) (he : h e = 0)
    (henergy : energy h = energy g) : h = g := by
  have hz : energy (fun i => h i - g i) = 0 := by
    have := deleted_residual hg hh he
    linarith
  funext i
  have hi : (h i - g i)^2 ≤ energy (fun i => h i - g i) :=
    Finset.single_le_sum (fun j _ => sq_nonneg (h j - g j)) (Finset.mem_univ i)
  rw [hz] at hi
  nlinarith [sq_nonneg (h i - g i)]

def bypass (e : E) (g : E → ℝ) (i : E) : ℝ := by
  classical
  exact if i = e then 1 else -g i

def reroute (f : E → ℝ) (e : E) (g : E → ℝ) (i : E) : ℝ :=
  f i - f e * bypass e g i

lemma bypass_circulation {G : Net V E} {e : E} {g : E → ℝ} {u : V → ℝ}
    (hg : Deleted G (G.tail e) (G.head e) e g u) (p : V → ℝ) :
    ∑ i, bypass e g i * grad G p i = 0 := by
  classical
  have hpoint : ∀ i, bypass e g i = (if i = e then 1 else 0) - g i := by
    intro i
    by_cases h : i = e
    · subst i; simp [bypass, hg.2.1]
    · simp [bypass, h]
  simp only [hpoint, sub_mul, Finset.sum_sub_distrib, hg.1 p]
  simp [grad]

lemma bypass_energy {G : Net V E} {e : E} {g : E → ℝ} {u : V → ℝ}
    (hg : Deleted G (G.tail e) (G.head e) e g u) :
    energy (bypass e g) = 1 + energy g := by
  classical
  unfold energy
  calc
    _ = ∑ i, ((if i = e then (1 : ℝ) else 0) + g i ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = e
      · subst i; simp [bypass, hg.2.1]
      · simp [bypass, h]
    _ = _ := by simp [Finset.sum_add_distrib]

lemma reroute_deleted {G : Net V E} {x y : V} {e : E} {f g : E → ℝ} {p u : V → ℝ}
    (hf : UnitFlow G x y f) (hfp : f = grad G p)
    (hg : Deleted G (G.tail e) (G.head e) e g u) :
    Deleted G x y e (reroute f e g) (fun v => p v + f e * u v) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro q
    change (∑ i, (f i - f e * bypass e g i) * grad G q i) = _
    calc
      _ = (∑ i, f i * grad G q i) - f e * ∑ i, bypass e g i * grad G q i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hf q, bypass_circulation hg]; ring
  · simp [reroute, bypass]
  · intro i hi
    simp only [reroute, bypass, ite_eq_right hi, hg.2.2 i hi, grad]
    have hp := congrFun hfp i
    dsimp [grad] at hp
    linarith

lemma reroute_drop {G : Net V E} {e : E} {f g : E → ℝ} {p u : V → ℝ}
    (hfp : f = grad G p) (hg : Deleted G (G.tail e) (G.head e) e g u) :
    grad G (fun v => p v + f e * u v) e = (1 + energy g) * f e := by
  have hp := congrFun hfp e
  have hu := deleted_energy hg
  dsimp [grad] at hp ⊢
  rw [hu]
  nlinarith

lemma reroute_energy {G : Net V E} {x y : V} {e : E} {f g : E → ℝ} {p u : V → ℝ}
    (hf : UnitFlow G x y f) (hfp : f = grad G p)
    (hg : Deleted G (G.tail e) (G.head e) e g u) :
    energy (reroute f e g) = energy f + (f e)^2 * (1 + energy g) := by
  have hunit := (reroute_deleted hf hfp hg).1
  rw [residual_identity ⟨hf, ⟨p, hfp⟩⟩ hunit, ← bypass_energy hg]
  congr 1
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [reroute]
  ring

lemma bypass_pairing {G : Net V E} {e : E} {g : E → ℝ} {u : V → ℝ}
    (hg : Deleted G (G.tail e) (G.head e) e g u) (h : E → ℝ) :
    ∑ i, bypass e g i * h i =
      (1 + energy g) * h e - ∑ i, h i * grad G u i := by
  classical
  have hu : grad G u e = energy g := by
    simpa [grad] using (deleted_energy hg).symm
  calc
    _ = ∑ i, ((if i = e then (1 + energy g) * h i else 0) - h i * grad G u i) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = e
      · subst i; simp [bypass, hu]; ring
      · simp [bypass, hi, hg.2.2 i hi]; ring
    _ = _ := by simp [Finset.sum_sub_distrib]

lemma bypass_deficit {G : Net V E} {x y : V} {e : E} {f g t : E → ℝ} {p u : V → ℝ}
    (hf : UnitFlow G x y f) (hfp : f = grad G p)
    (hg : Deleted G (G.tail e) (G.head e) e g u)
    (ht : UnitFlow G x y t) (hte : t e = 1) :
    (1 + energy g) * (1 - f e)^2 ≤ energy t - energy f := by
  have hpair : ∑ i, bypass e g i * (t i - f i) = (1 + energy g) * (1 - f e) := by
    rw [bypass_pairing hg]
    simp only [sub_mul, Finset.sum_sub_distrib, ht u, hf u, sub_self, sub_zero, hte]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (bypass e g) (fun i => t i - f i)
  rw [hpair] at hc
  change ((1 + energy g) * (1 - f e))^2 ≤ energy (bypass e g) * energy (fun i => t i - f i) at hc
  rw [bypass_energy hg] at hc
  have hres := residual_identity ⟨hf, ⟨p, hfp⟩⟩ ht
  have ha : 0 < 1 + energy g := by have := energy_nonneg g; linarith
  nlinarith [mul_pos ha (show 0 < 1 by norm_num)]

lemma reroute_drop_identity {G : Net V E} {x y : V} {e : E} {f g : E → ℝ} {p u : V → ℝ}
    (hf : UnitFlow G x y f) (hfp : f = grad G p)
    (hg : Deleted G (G.tail e) (G.head e) e g u) :
    f e * grad G (fun v => p v + f e * u v) e = energy (reroute f e g) - energy f := by
  rw [reroute_drop hfp hg, reroute_energy hf hfp hg]
  ring

lemma reroute_drop_bound {G : Net V E} {x y : V} {e : E} {f g t : E → ℝ} {p u : V → ℝ}
    (hf : UnitFlow G x y f) (hfp : f = grad G p)
    (hg : Deleted G (G.tail e) (G.head e) e g u)
    (ht : UnitFlow G x y t) (hte : t e = 1)
    (hinc : 0 < energy (reroute f e g) - energy f) :
    (1 - 1 / f e)^2 ≤ (energy t - energy f) / (energy (reroute f e g) - energy f) := by
  have hfe : f e ≠ 0 := by
    intro h
    rw [reroute_energy hf hfp hg, h] at hinc
    norm_num at hinc
  apply (le_div_iff₀ hinc).2
  rw [reroute_energy hf hfp hg]
  have heq : (1 - 1 / f e)^2 * (energy f + (f e)^2 * (1 + energy g) - energy f) =
      (1 + energy g) * (1 - f e)^2 := by
    field_simp
    ring
  rw [heq]
  exact bypass_deficit hf hfp hg ht hte
