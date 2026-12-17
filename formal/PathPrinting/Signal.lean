module

public import PathPrinting.Flow

@[expose] public section
noncomputable section
namespace PathPrinting.Signal
open scoped BigOperators
variable {V E : Type*} [Fintype V] [Fintype E]

def cost (G : Flow.Net V E) (x y : V) (c : V → ℝ)
    (k τ s : ℝ) (r : V → ℝ) :=
  (1-r x)^2 + (s-r y)^2 +
    k * (Flow.energy (Flow.grad G r) + τ * ∑ i, c i * (r i)^2)

def Stationary (G : Flow.Net V E) (x y : V) (k : ℝ) (r : V → ℝ) :=
  ∀ p : V → ℝ, (r x-1)*p x+(r y+1)*p y +
    k*∑ i, Flow.grad G r i * Flow.grad G p i = 0

/-- Conditional ground-state transform: the bounded stationary ground state
is supplied as an assumption, not constructed here. -/
theorem transform_bound (G : Flow.Net V E) (x y : V) (c : V → ℝ)
    (k τ : ℝ) (r g : V → ℝ) (hk : 0 ≤ k) (hτ : 0 ≤ τ)
    (hc : ∀ i, 0 ≤ c i) (hs : Stationary G x y k r)
    (hr : ∀ v, |r v| ≤ 1) :
    cost G x y c k τ (-1) (fun v => r v * g v) -
      cost G x y c k 0 (-1) r ≤ cost G x y c k τ 1 g := by
  have hr' (v : V) : -1 ≤ r v ∧ r v ≤ 1 := abs_le.mp (hr v)
  let p : V → ℝ := fun v => r v * (g v ^ 2 - 1)
  have hstat := hs p
  have hedge : (∑ i, (Flow.grad G (fun v => r v * g v) i)^2) -
      (∑ i, (Flow.grad G r i)^2) =
      (∑ i, Flow.grad G r i * Flow.grad G p i) +
      ∑ i, r (G.tail i) * r (G.head i) * (Flow.grad G g i)^2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [Flow.grad, p]
    ring
  have he_bound : (∑ i, r (G.tail i) * r (G.head i) * (Flow.grad G g i)^2) ≤
      ∑ i, (Flow.grad G g i)^2 := by
    apply Finset.sum_le_sum
    intro i _
    have ha := hr' (G.tail i)
    have hb := hr' (G.head i)
    have hprod : r (G.tail i) * r (G.head i) ≤ 1 := by
      have ha' : 0 ≤ 1 + r (G.tail i) := by linarith
      have hb' : 0 ≤ 1 + r (G.head i) := by linarith
      nlinarith [mul_nonneg ha' (sub_nonneg.mpr hb.2),
        mul_nonneg (sub_nonneg.mpr ha.2) hb']
    exact mul_le_of_le_one_left (sq_nonneg _) hprod
  have hc_bound : (∑ i, c i * (r i * g i)^2) ≤ ∑ i, c i * (g i)^2 := by
    apply Finset.sum_le_sum
    intro i _
    have hsq : (r i)^2 ≤ 1 := by
      have h := hr' i
      nlinarith
    have := mul_nonneg (hc i) (sq_nonneg (g i))
    nlinarith [mul_nonneg this (sub_nonneg.mpr hsq)]
  have hx : r x * (g x - 1)^2 ≤ (g x - 1)^2 :=
    mul_le_of_le_one_left (sq_nonneg _) (hr' x).2
  have hy : -r y * (g y - 1)^2 ≤ (g y - 1)^2 :=
    mul_le_of_le_one_left (sq_nonneg _) (by linarith [(hr' y).1])
  have he := mul_nonneg hk (sub_nonneg.mpr he_bound)
  have hv := mul_nonneg (mul_nonneg hk hτ) (sub_nonneg.mpr hc_bound)
  simp only [cost, Flow.energy, zero_mul, add_zero]
  dsimp [p] at hstat
  nlinarith [hedge]

/-- Every stationary point is a global minimum for the unpenalized
minus cost; adding a nonnegative vertex penalty cannot lower it. -/
theorem ground_lower (G : Flow.Net V E) (x y : V) (c : V → ℝ)
    (k τ : ℝ) (r f : V → ℝ) (hk : 0 ≤ k) (hτ : 0 ≤ τ)
    (hc : ∀ i, 0 ≤ c i) (hs : Stationary G x y k r) :
    cost G x y c k 0 (-1) r ≤ cost G x y c k τ (-1) f := by
  let p : V → ℝ := fun v => f v - r v
  have hstat := hs p
  have henergy : Flow.energy (Flow.grad G f) =
      Flow.energy (Flow.grad G r) +
        2 * (∑ i, Flow.grad G r i * Flow.grad G p i) +
        Flow.energy (Flow.grad G p) := by
    unfold Flow.energy
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [Flow.grad, p]
    ring
  have hp := Flow.energy_nonneg (Flow.grad G p)
  have hc' : 0 ≤ ∑ i, c i * (f i)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  have hn := mul_nonneg hk hp
  have hn' := mul_nonneg (mul_nonneg hk hτ) hc'
  simp only [cost, zero_mul, add_zero]
  dsimp [p] at hstat
  nlinarith [henergy, sq_nonneg (f x-r x), sq_nonneg (f y-r y)]

/-- The signal sandwich holds for any supplied minus minimizer and plus
test value. Existence and boundedness of the ground state are separate. -/
theorem signal_bounds (G : Flow.Net V E) (x y : V) (c : V → ℝ)
    (k τ : ℝ) (r f g : V → ℝ) (hk : 0 ≤ k) (hτ : 0 ≤ τ)
    (hc : ∀ i, 0 ≤ c i) (hs : Stationary G x y k r)
    (hr : ∀ v, |r v| ≤ 1)
    (hmin : ∀ z, cost G x y c k τ (-1) f ≤ cost G x y c k τ (-1) z) :
    0 ≤ cost G x y c k τ (-1) f / 2 - cost G x y c k 0 (-1) r / 2 ∧
      cost G x y c k τ (-1) f / 2 - cost G x y c k 0 (-1) r / 2 ≤
        cost G x y c k τ 1 g / 2 := by
  have h₁ := ground_lower G x y c k τ r f hk hτ hc hs
  have h₂ := transform_bound G x y c k τ r g hk hτ hc hs hr
  have h₃ := hmin (fun v => r v * g v)
  constructor <;> linarith
