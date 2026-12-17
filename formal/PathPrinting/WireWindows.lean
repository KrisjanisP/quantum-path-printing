module

public import PathPrinting.WireCover

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph

theorem group_cover {I V A : Type*} [Finite I]
    (B : I → Set V) (E : V → Prop) (P : A → Prop) (R : V → A → Prop)
    (hc : ∀ x, E x → ∃ i, x ∈ B i)
    (hw : ∀ x, E x → ∃ a, P a ∧ R x a)
    (hf : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, ∀ a, P a → R x a → R y a) :
    ∃ W : Set A, W.Finite ∧ W.ncard ≤ Nat.card I ∧ (∀ a ∈ W, P a) ∧
      ∀ x, E x → ∃ a ∈ W, R x a := by
  classical
  let J := {i : I // ∃ x, x ∈ B i ∧ E x}
  have hW (i : J) : ∃ x a, x ∈ B i.val ∧ P a ∧ R x a := by
    obtain ⟨x, hx, he⟩ := i.property
    obtain ⟨a, hp, hr⟩ := hw x he
    exact ⟨x, a, hx, hp, hr⟩
  choose x a h using hW
  refine ⟨Set.range a, Set.finite_range a, ?_, ?_, ?_⟩
  · rw [← Nat.card_coe_set_eq]
    exact (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans
      (Nat.card_le_card_of_injective (Subtype.val : J → I) Subtype.val_injective)
  · rintro _ ⟨i, rfl⟩
    exact (h i).2.1
  · intro y hy
    obtain ⟨i, hi⟩ := hc y hy
    let j : J := ⟨i, y, hi, hy⟩
    exact ⟨a j, ⟨j, rfl⟩, hf i (x j) (h j).1 y hi (a j) (h j).2.1 (h j).2.2⟩

end PathPrinting.Blocks
