module

public import PathPrinting.TallyCode

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open MeasureTheory ProbabilityTheory
open scoped ENNReal

def fairWord : (n : ℕ) → PMF (Fin n → Bool)
  | 0 => PMF.pure (fun i => Fin.elim0 i)
  | n + 1 => (uniformSymbol Bool).bind fun b => (fairWord n).map (Fin.cons b)

private theorem uniformSymbol_apply (A : Type) [Fintype A] [Nonempty A] (a : A) :
    uniformSymbol A a = (Fintype.card A : ℝ≥0∞)⁻¹ := by
  classical
  let _ : MeasurableSpace A := ⊤
  let _ : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  simp [uniformSymbol, Measure.toPMF_apply, uniformOn_univ]

private theorem map_equiv_uniform {A B : Type} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (e : A ≃ B) :
    (uniformSymbol A).map e = uniformSymbol B := by
  classical
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [uniformSymbol_apply, Fintype.card_congr e]
  · intro a ha
    simp only [ite_eq_right_iff]
    intro h
    exact (ha (e.injective (by simpa using h.symm))).elim

private theorem uniform_cons (n : ℕ) :
    ((uniformSymbol Bool).bind fun b =>
      (uniformSymbol (Fin n → Bool)).map (Fin.cons b)) =
      uniformSymbol (Fin (n + 1) → Bool) := by
  classical
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
    Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
  have h : ((uniformSymbol Bool).bind fun b =>
      (uniformSymbol (Fin n → Bool)).map (Fin.cons b)) =
      (uniformSymbol (Bool × (Fin n → Bool))).map e := by
    ext w
    rw [PMF.bind_apply, PMF.map_apply, tsum_eq_single (e.symm w)]
    · simp only [e, Equiv.apply_symm_apply, ↓reduceIte]
      rw [tsum_eq_single (w 0)]
      · rw [PMF.map_apply, tsum_eq_single (Fin.tail w)]
        · simp [uniformSymbol_apply, Fintype.card_prod, Nat.cast_mul]
          rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp))]
        · intro a ha
          simp only [ite_eq_right_iff]
          intro hw
          exfalso
          apply ha
          simpa using congrArg Fin.tail hw.symm
      · intro b hb
        have hn : ∀ a, w ≠ Fin.cons b a := by
          intro a hw
          apply hb
          simpa using (congrFun hw 0).symm
        simp [PMF.map_apply, hn]
    · intro a ha
      simp only [ite_eq_right_iff]
      intro hw
      exact (ha (e.injective (by simpa using hw.symm))).elim
  rw [h, map_equiv_uniform]

theorem fairWord_eq (n : ℕ) : fairWord n = uniformSymbol (Fin n → Bool) := by
  induction n with
  | zero =>
    ext w
    have hw : w = (fun i : Fin 0 => Fin.elim0 i) := by
      funext i
      exact Fin.elim0 i
    subst w
    simp [fairWord, uniformSymbol_apply]
  | succ n ih =>
    simpa [fairWord, ih] using uniform_cons n

theorem fairWord_decode {A : Type} [Fintype A] [Nonempty A] {n : ℕ}
    (e : A ≃ (Fin n → Bool)) :
    (fairWord n).map e.symm = uniformSymbol A := by
  rw [fairWord_eq, map_equiv_uniform]

end PathPrinting.Forest
