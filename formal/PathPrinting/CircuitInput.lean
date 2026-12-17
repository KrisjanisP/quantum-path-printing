module

public import PathPrinting.UnitaryFlags

@[expose] public section
noncomputable section
namespace PathPrinting.Comparison

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Blank flags, arbitrary initial comparison amplitudes. -/
def fresh (b k : ℕ) (x : Fin (2^b) → H →L[ℝ] H) (v : H) : Wave b k H :=
  fun f => if ∀ i, f i = false then fun i => x i v else 0

private theorem xor_zero (q r : Bool) : (q ^^ r) = false ↔ q = r := by
  cases q <;> cases r <;> decide

theorem branch_fresh (b m k : ℕ) (U : H →L[ℝ] H) (q : Bool)
    (x : Fin (2^b) → H →L[ℝ] H) (v : H) :
    branch b m k U q (fresh b (k+1) x v) =
      fresh b k (flagged (mix (hadamard b) (gate m k U (mix (hadamard b) x))) q) v := by
  funext f j
  have he : (∀ i, Fin.cons (α := fun _ : Fin (k+1) => Bool)
      (q ^^ decide (j ≠ 0)) f i = false) ↔ q = decide (j ≠ 0) ∧ ∀ i, f i = false := by
    rw [Fin.forall_fin_succ, Fin.cons_zero, xor_zero]
    simp only [Fin.cons_succ]
  change layer b m k U (fresh b (k+1) x v (Fin.cons (q ^^ decide (j ≠ 0)) f)) j = _
  simp only [fresh, he]
  by_cases hf : ∀ i, f i = false
  · rw [ite_eq_left hf,flagged]
    by_cases hq : q = decide (j ≠ 0)
    · rw [ite_eq_left (And.intro hq hf),ite_eq_left hq]
      exact layer_apply b m k U x v j
    · rw [ite_eq_right (fun h => hq h.1),ite_eq_right hq,map_zero]
      rfl
  · simp [hf]

theorem circuit_fresh (b : ℕ) (z : ℝ) (U : H →L[ℝ] H) (k : ℕ)
    (x : Fin (2^b) → H →L[ℝ] H) (v : H) (f : Fin k → Bool) (j : Fin (2^b)) :
    circuit b z U k (fresh b k x v) f j = run b z U (hadamard b) k x f j v := by
  induction k generalizing x with
  | zero => simp [circuit,fresh,run]
  | succ k ih =>
    rw [circuit,run]
    simp only [stack,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.comp_apply,branch_fresh]
    by_cases h : f 0 = true
    · by_cases ht : ∀ i, Fin.tail f i = false <;> simp [h,fresh,ht]
    · simp only [h]
      exact ih _ _

end PathPrinting.Comparison
