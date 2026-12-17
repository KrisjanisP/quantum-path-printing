module

public import PathPrinting.Flow
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
namespace PathPrinting.Slots
open scoped BigOperators

abbrev Idx (A E D : Type) := A ⊕ ((E × Bool) ⊕ D)
abbrev Space (A E D : Type) := EuclideanSpace ℝ (Idx A E D)

structure Layout (V A E D : Type) where
  G : Flow.Net V E
  pin : A → V
  spare : D → V
  aux : D → Bool

variable {V A E D : Type} [Fintype A] [Fintype E] [Fintype D] [Fintype V]

def Layout.owner (L : Layout V A E D) : Idx A E D → V
  | .inl a => L.pin a
  | .inr (.inl (e, true)) => L.G.tail e
  | .inr (.inl (e, false)) => L.G.head e
  | .inr (.inr d) => L.spare d

def Layout.isAux (L : Layout V A E D) : Idx A E D → Bool
  | .inl _ => true
  | .inr (.inl _) => false
  | .inr (.inr d) => L.aux d

def Layout.Valid (L : Layout V A E D) (c : V → ℝ) (h : ℝ) : Prop := by
  classical
  exact (∀ v, (∑ i : Idx A E D, if L.owner i = v ∧ L.isAux i = false then (1 : ℝ) else 0) = c v) ∧
  (∀ v, (∑ i : Idx A E D, if L.owner i = v ∧ L.isAux i = true then (1 : ℝ) else 0) = h * c v)

def Layout.lift (L : Layout V A E D) (h α : ℝ) : (V → ℝ) →ₗ[ℝ] Space A E D where
  toFun f := WithLp.toLp 2 (fun i => (if L.isAux i then α / 2 else α * Real.sqrt h / 2) * f (L.owner i))
  map_add' f g := by ext i; simp [mul_add]
  map_smul' r f := by ext i; simp [mul_left_comm]

lemma Layout.lift_norm_sq (L : Layout V A E D) (c : V → ℝ) (h α : ℝ)
    (hv : L.Valid c h) (hh : 0 ≤ h) (f : V → ℝ) :
    ‖L.lift h α f‖ ^ 2 = α^2 * (h / 2) * (∑ v, c v * (f v)^2) := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsqrt := Real.sq_sqrt hh
  calc
    _ = ∑ i : Idx A E D, ∑ v : V,
        ((if L.owner i = v ∧ L.isAux i = false then α^2 * h / 4 else 0) * (f v)^2 +
        (if L.owner i = v ∧ L.isAux i = true then α^2 / 4 else 0) * (f v)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      change ((if L.isAux i then α / 2 else α * Real.sqrt h / 2) * f (L.owner i))^2 = _
      rw [Finset.sum_eq_single (L.owner i)]
      · cases L.isAux i <;> simp
        all_goals ring_nf
        rw [hsqrt]
        ring
      · intro v _ hvne
        simp [hvne.symm]
      · simp
    _ = ∑ v : V, ∑ i : Idx A E D,
        ((if L.owner i = v ∧ L.isAux i = false then α^2 * h / 4 else 0) * (f v)^2 +
        (if L.owner i = v ∧ L.isAux i = true then α^2 / 4 else 0) * (f v)^2) := Finset.sum_comm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      have hg := hv.1 v
      have ha := hv.2 v
      calc
        _ = (α^2 * h / 4 * (∑ i : Idx A E D, if L.owner i = v ∧ L.isAux i = false then (1 : ℝ) else 0) +
             α^2 / 4 * (∑ i : Idx A E D, if L.owner i = v ∧ L.isAux i = true then (1 : ℝ) else 0)) * (f v)^2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, Finset.mul_sum, Finset.mul_sum]
          congr 2 <;> apply Finset.sum_congr rfl <;> intro i _ <;> split <;> simp_all
        _ = _ := by rw [hg, ha]; ring

lemma norm_sq (w : Space A E D) :
    ‖w‖^2 = (∑ a, w (.inl a)^2) +
      (∑ e, (w (.inr (.inl (e, true)))^2 + w (.inr (.inl (e, false)))^2)) +
      ∑ d, w (.inr (.inr d))^2 := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp [add_assoc]
