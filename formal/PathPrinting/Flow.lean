module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
namespace PathPrinting.Flow
open scoped BigOperators
variable {V E : Type*} [Fintype E]

structure Net (V E : Type*) where
  tail : E → V
  head : E → V

def grad (G : Net V E) (p : V → ℝ) (i : E) := p (G.tail i) - p (G.head i)
def energy (f : E → ℝ) := ∑ i, f i ^ 2
def UnitFlow (G : Net V E) (x y : V) (f : E → ℝ) :=
  ∀ p : V → ℝ, ∑ i, f i * grad G p i = p x - p y
def Electric (G : Net V E) (x y : V) (f : E → ℝ) :=
  UnitFlow G x y f ∧ ∃ p, f = grad G p
def Mark (G : Net V E) (x y : V) (t : E → ℝ) (e : E) :=
  ∀ z, UnitFlow G x y z → z e = 0 → energy t ≤ energy z

lemma energy_nonneg (f : E → ℝ) : 0 ≤ energy f := by
  exact Finset.sum_nonneg fun i _ => sq_nonneg (f i)

lemma residual_identity {G : Net V E} {x y : V} {f g : E → ℝ}
    (hf : Electric G x y f) (hg : UnitFlow G x y g) :
    energy g = energy f + energy (fun i => g i - f i) := by
  obtain ⟨p, rfl⟩ := hf.2
  have hcross : ∑ i, (g i - grad G p i) * grad G p i = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, hg p, hf.1 p, sub_self]
  unfold energy
  rw [← Finset.sum_add_distrib]
  have heq : ∑ i, (g i ^ 2 - ((grad G p i) ^ 2 + (g i - grad G p i) ^ 2)) = 0 := by
    calc
      _ = 2 * ∑ i, (g i - grad G p i) * grad G p i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hcross]; ring
  rw [Finset.sum_sub_distrib] at heq
  linarith

lemma energy_eq_unique {G : Net V E} {x y : V} {f g : E → ℝ}
    (hf : Electric G x y f) (hg : UnitFlow G x y g)
    (h : energy g = energy f) : g = f := by
  have hz : energy (fun i => g i - f i) = 0 := by
    have := residual_identity hf hg
    linarith
  funext i
  have hi : (g i - f i)^2 ≤ energy (fun i => g i - f i) := by
    exact Finset.single_le_sum (fun j _ => sq_nonneg (g j - f j)) (Finset.mem_univ i)
  rw [hz] at hi
  nlinarith [sq_nonneg (g i - f i)]

lemma energy_pos {G : Net V E} {x y : V} {f : E → ℝ}
    (hf : UnitFlow G x y f) (hxy : x ≠ y) : 0 < energy f := by
  classical
  have hne : energy f ≠ 0 := by
    intro h
    have hf0 : f = 0 := by
      funext i
      have hi : (f i)^2 ≤ energy f := Finset.single_le_sum (fun j _ => sq_nonneg (f j)) (Finset.mem_univ i)
      rw [h] at hi
      simp only [Pi.zero_apply]
      nlinarith [sq_nonneg (f i)]
    have hp := hf (fun v => if v = x then 1 else 0)
    rw [hf0] at hp
    simp [Ne.symm hxy] at hp
  exact lt_of_le_of_ne (energy_nonneg f) (Ne.symm hne)

lemma marked_current {G : Net V E} {x y : V} {t f : E → ℝ} {e : E}
    (ht : UnitFlow G x y t) (hte : t e = 1) (hf : Electric G x y f)
    (hm : Mark G x y t e) : 1 / 2 ≤ f e := by
  by_contra hn
  have ha : f e < 1 / 2 := lt_of_not_ge hn
  have hd : 0 < 1 - f e := by linarith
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
      _ = _ := by rw [hf.1 p, ht p]; ring
  have hze : z e = 0 := by
    dsimp [z, c]
    rw [hte]
    field_simp
    ring
  have hdelta : energy (fun i => f i - t i) = energy t - energy f := by
    have h := residual_identity hf ht
    have he : energy (fun i => f i - t i) = energy (fun i => t i - f i) := by
      unfold energy
      apply Finset.sum_congr rfl
      intro i _
      ring
    linarith
  have hstrict : energy f < energy t := by
    have hle := residual_identity hf ht
    have hn0 := energy_nonneg (fun i => t i - f i)
    have hne : t ≠ f := by
      intro h
      have := congrFun h e
      rw [hte] at this
      linarith
    have hneq : energy t ≠ energy f := fun h => hne (energy_eq_unique hf ht h)
    exact lt_of_le_of_ne (by linarith) (Ne.symm hneq)
  have hzenergy : energy z = energy f + c^2 * (energy t - energy f) := by
    rw [residual_identity hf hz]
    congr 1
    rw [← hdelta]
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [z]
    ring
  have hc : c^2 < 1 := by
    dsimp [c]
    rw [div_pow, div_lt_one (sq_pos_of_pos hd)]
    nlinarith
  have hm' := hm z hz hze
  rw [hzenergy] at hm'
  nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hstrict)]

lemma marked_mass {G : Net V E} {x y : V} {t f : E → ℝ} (marks : Finset E)
    {β : ℝ} (ht : UnitFlow G x y t) (hf : Electric G x y f) (hxy : x ≠ y)
    (hforward : ∀ e ∈ marks, t e = 1) (hmark : ∀ e ∈ marks, Mark G x y t e)
    (hcount : β * energy f ≤ (marks.card : ℝ)) :
    β / 4 ≤ ∑ e ∈ marks, (f e)^2 / energy f := by
  have hp := energy_pos hf.1 hxy
  have hsum : (marks.card : ℝ) / 4 ≤ ∑ e ∈ marks, (f e)^2 := by
    calc
      _ = ∑ _e ∈ marks, (1 / 4 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro e he
        have h := marked_current ht (hforward e he) hf (hmark e he)
        nlinarith
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ hp).2
  calc
    β / 4 * energy f ≤ (marks.card : ℝ) / 4 := by linarith
    _ ≤ _ := hsum
