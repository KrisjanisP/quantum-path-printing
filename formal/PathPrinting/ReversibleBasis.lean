module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
namespace PathPrinting.Ripple

variable {A B H : Type}

def permute (p : Equiv.Perm A) (v : A → H) : A → H :=
  fun i => v (p.symm i)

theorem permute_trans (p q : Equiv.Perm A) (v : A → H) :
    permute (p.trans q) v = permute q (permute p v) := by
  rfl

theorem permute_energy [Fintype A] [NormedAddCommGroup H]
    (p : Equiv.Perm A) (v : A → H) :
    (∑ i, ‖permute p v i‖ ^ 2) = ∑ i, ‖v i‖ ^ 2 := by
  exact p.symm.sum_comp (fun i => ‖v i‖ ^ 2)

def inject [Zero H] (e : A ↪ B) (v : A → H) : B → H :=
  Function.extend e v (fun _ => 0)

theorem inject_apply [Zero H] (e : A ↪ B) (v : A → H) (i : A) :
    inject e v (e i) = v i := by
  exact e.injective.extend_apply v _ i

theorem permute_inject [Zero H] (e : A ↪ B) (p : Equiv.Perm B)
    (q : Equiv.Perm A) (h : ∀ i, p (e i) = e (q i)) (v : A → H) :
    permute p (inject e v) = inject e (permute q v) := by
  classical
  funext b
  by_cases hb : ∃ i, e i = b
  · obtain ⟨i, rfl⟩ := hb
    have hp : p.symm (e i) = e (q.symm i) := by
      apply p.injective
      simp [h]
    simp [permute, hp, inject_apply]
  · have hp : ¬ ∃ i, e i = p.symm b := by
      rintro ⟨i, hi⟩
      apply hb
      refine ⟨q i, ?_⟩
      rw [← h i, hi, p.apply_symm_apply]
    simp [permute, inject, Function.extend_apply' _ _ _ hp,
      Function.extend_apply' _ _ _ hb]

/-- Reindexing is a linear isometric equivalence of the complex basis space. -/
def permute_unitary [Fintype A] (p : Equiv.Perm A) :
    EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ p

theorem permute_unitary_apply [Fintype A] (p : Equiv.Perm A)
    (v : EuclideanSpace ℂ A) (i : A) :
    permute_unitary p v i = permute p v i := by
  rfl

end PathPrinting.Ripple
