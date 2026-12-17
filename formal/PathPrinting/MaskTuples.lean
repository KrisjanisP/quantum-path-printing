module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Card

@[expose] public section
namespace PathPrinting.Blocks.Thin

/-- The value at `j` occurs only at `j`. -/
def SingletonAt {I : Type} {k : ℕ} (f : Fin (2 * k) → I) (j : Fin (2 * k)) : Prop :=
  ∀ i, f i = f j → i = j

/-- Bound the number of tuples of length `2 * k` with no singleton value by
counting factorizations through `Fin k`. -/
theorem tuples_le (k : ℕ) (I : Type) [Fintype I] :
    ({f : Fin (2 * k) → I | ¬ ∃ j, SingletonAt f j} : Set _).ncard ≤
      Fintype.card I ^ k * k ^ (2 * k) := by
  classical
  let compose : (Fin k → I) × (Fin (2 * k) → Fin k) → (Fin (2 * k) → I) :=
    fun p => p.1 ∘ p.2
  have hsub : {f : Fin (2 * k) → I | ¬ ∃ j, SingletonAt f j} ⊆ Set.range compose := by
    intro f hf
    let s : Finset I := Finset.univ.image f
    have hfiber (y : I) (hy : y ∈ s) :
        2 ≤ (Finset.univ.filter fun i => f i = y).card := by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
      have hnot : ¬ SingletonAt f j := fun h => hf ⟨j, h⟩
      obtain ⟨i, hi, hij⟩ : ∃ i, f i = f j ∧ i ≠ j := by
        simpa only [SingletonAt, not_forall, exists_prop] using hnot
      exact Finset.one_lt_card.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.trans hj⟩,
          j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hij⟩
    have hsum : (∑ y ∈ s, (Finset.univ.filter fun i => f i = y).card) = 2 * k := by
      simpa only [s, Finset.card_univ, Fintype.card_fin] using
        (Finset.card_eq_sum_card_image f Finset.univ).symm
    have hle : s.card * 2 ≤ 2 * k := by
      calc
        s.card * 2 = ∑ _y ∈ s, (2 : ℕ) := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
        _ ≤ ∑ y ∈ s, (Finset.univ.filter fun i => f i = y).card := Finset.sum_le_sum hfiber
        _ = 2 * k := hsum
    have hs : s.card ≤ k := by omega
    let e : ↥s ↪ Fin k := s.equivFin.toEmbedding.trans (Fin.castLEEmb hs)
    let label (i : Fin (2 * k)) : ↥s := ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
    -- Use entries of `f` as defaults, so no inhabitant of `I` is required.
    let fallback (a : Fin k) : I := f (Fin.castLE (by omega) a)
    refine ⟨⟨Function.extend e Subtype.val fallback, fun i => e (label i)⟩, ?_⟩
    funext i
    exact e.injective.extend_apply Subtype.val fallback (label i)
  refine (Set.ncard_le_ncard hsub).trans ?_
  simpa only [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_pi_const, Fintype.card_fin] using
    (Set.ncard_image_le (s := Set.univ) (f := compose))

end PathPrinting.Blocks.Thin
