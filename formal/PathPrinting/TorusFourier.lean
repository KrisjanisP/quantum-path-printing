module

public import PathPrinting.Shears
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace PathPrinting.SeedWalk

open scoped ComplexConjugate
variable {u : ℕ}

def mode (p x : Torus u) : ℂ := ZMod.stdAddChar (p.1*x.1 + p.2*x.2)

/-- Counting measure on both sides, with the factor of |S| in Parseval. -/
def spectrum (v : Torus u → ℝ) (p : Torus u) : ℂ :=
  ∑ x, (v x : ℂ) * mode p x

lemma mode_ortho (x y : Torus u) :
    (∑ p : Torus u, mode p x * conj (mode p y)) =
      if x = y then (Fintype.card (Torus u) : ℂ) else 0 := by
  have h (p : Torus u) : mode p x * conj (mode p y) =
      ZMod.stdAddChar (p.1*(x.1-y.1)) * ZMod.stdAddChar (p.2*(x.2-y.2)) := by
    rw [mode, mode, AddChar.starComp_apply (by simp [ringChar.eq] : 0 < ringChar (ZMod (2^u))),
      AddChar.inv_apply, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [h,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _)]
  by_cases a : x.1 = y.1 <;> by_cases b : x.2 = y.2 <;>
    simp [sub_eq_zero, Prod.ext_iff, a, b, Torus, Fintype.card_prod]

theorem parseval (v : Torus u → ℝ) :
    (∑ p, ‖spectrum v p‖^2) = (Fintype.card (Torus u):ℝ) * ∑ x, (v x)^2 := by
  apply Complex.ofReal_injective
  push_cast
  have hm (p : Torus u) : (‖spectrum v p‖ : ℂ)^2 =
      ∑ x, ∑ y, ((v x : ℂ) * v y) * (mode p x * conj (mode p y)) := by
    rw [← Complex.mul_conj']
    simp only [spectrum,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  simp only [hm]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum,mode_ortho]
  ring

lemma spectrum_zero (v : Torus u → ℝ) (hv : ∑ x, v x = 0) : spectrum v 0 = 0 := by
  simpa [spectrum,mode] using congrArg Complex.ofReal hv

def shift (v : Torus u → ℝ) (i : Fin 4) (x : Torus u) : ℝ :=
  v ((forward u i).symm x) - v x

lemma spectrum_shift (v : Torus u → ℝ) (i : Fin 4) (p : Torus u) :
    spectrum (shift v i) p = (∑ x, (v x : ℂ) * mode p (forward u i x)) - spectrum v p := by
  simp only [spectrum,shift,Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib]
  congr 1
  rw [← Equiv.sum_comp (forward u i) (fun x => (v ((forward u i).symm x) : ℂ) * mode p x)]
  simp

end PathPrinting.SeedWalk
