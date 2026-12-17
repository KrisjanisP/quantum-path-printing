module

public import PathPrinting.UnitaryStage
public import PathPrinting.FlagEnergy

@[expose] public section
noncomputable section
namespace PathPrinting.Comparison

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev Wave (b k : ℕ) (H : Type) := (Fin k → Bool) → Fin (2^b) → H

def energy {b k : ℕ} (x : Wave b k H) := ∑ f, ∑ j, ‖x f j‖^2

/-- Slice at one *output* flag value. The layer acts on both input
values of the flag; the XOR is its own inverse. -/
def branch (b m k : ℕ) (U : H →L[ℝ] H) (q : Bool) :
    Wave b (k+1) H →ₗ[ℝ] Wave b k H where
  toFun x f j := layer b m k U (x (Fin.cons (q ^^ decide (j ≠ 0)) f)) j
  map_add' x y := by
    funext f j
    simp only [Pi.add_apply, map_add]
  map_smul' c x := by
    funext f j
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

theorem branch_energy (b m k : ℕ) (U : H →L[ℝ] H)
    (hu : ∀ v, ‖U v‖ = ‖v‖) (x : Wave b (k+1) H) :
    energy (branch b m k U true x) + energy (branch b m k U false x) = energy x := by
  unfold energy
  rw [split_flags k (fun f => ∑ j, ‖x f j‖^2), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  rw [← layer_energy b m k U hu (x (Fin.cons true f)),
    ← layer_energy b m k U hu (x (Fin.cons false f)), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = 0 <;> simp [branch,hj,add_comm]

/-- Only the false output slice continues to the smaller powers. -/
def stack {b k : ℕ} (yes no : Wave b (k+1) H →ₗ[ℝ] Wave b k H) :
    Wave b (k+1) H →ₗ[ℝ] Wave b (k+1) H where
  toFun x f := if f 0 then yes x (Fin.tail f) else no x (Fin.tail f)
  map_add' x y := by
    funext f
    by_cases h : f 0 = true <;> simp [h]
  map_smul' c x := by
    funext f
    by_cases h : f 0 = true <;> simp [h]

theorem stack_energy {b k : ℕ} (yes no : Wave b (k+1) H →ₗ[ℝ] Wave b k H)
    (x : Wave b (k+1) H) :
    energy (stack yes no x) = energy (yes x) + energy (no x) := by
  unfold energy
  rw [split_flags]
  simp [stack]

/-- Linear evolution on *all* flag and comparison inputs. The control
uses the flag after the XOR, including on nonblank input. -/
def circuit (b : ℕ) (z : ℝ) (U : H →L[ℝ] H) :
    (k : ℕ) → Wave b k H →ₗ[ℝ] Wave b k H
  | 0 => LinearMap.id
  | k+1 =>
    let m := dyadicNumerator b z k
    stack (branch b m k U true) ((circuit b z U k).comp (branch b m k U false))

theorem circuit_energy (b : ℕ) (z : ℝ) (U : H →L[ℝ] H)
    (hu : ∀ v, ‖U v‖ = ‖v‖) (k : ℕ) (x : Wave b k H) :
    energy (circuit b z U k x) = energy x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [circuit,stack_energy,LinearMap.comp_apply,ih,branch_energy _ _ _ _ hu]

end PathPrinting.Comparison
