module

public import PathPrinting.SlotFibers
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
open Slots

private theorem permute_fibers {I J R : Type} [Finite I]
    (g : J → R) (a b : I ↪ J) (h : ∀ i, g (b i) = g (a i)) :
    ∃ σ : Equiv.Perm J, (∀ j, g (σ j) = g j) ∧ ∀ i, σ (a i) = b i := by
  classical
  have hf (r : R) : ∃ σ : Equiv.Perm {j // g j = r},
      ∀ i : {i // g (a i) = r},
        σ ⟨a i, i.property⟩ = ⟨b i, (h i).trans i.property⟩ := by
    apply Equiv.Perm.exists_extending_pair
    · intro x y he
      apply Subtype.ext
      exact a.injective (congrArg Subtype.val he)
    · intro x y he
      apply Subtype.ext
      exact b.injective (congrArg Subtype.val he)
  let σ r := Classical.choose (hf r)
  refine ⟨(Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight σ).trans (Equiv.sigmaFiberEquiv g)), ?_, ?_⟩
  · intro j
    exact (σ (g j) ⟨j,rfl⟩).property
  · intro i
    exact congrArg Subtype.val (Classical.choose_spec (hf (g (a i))) ⟨i,rfl⟩)

theorem prescribe {V A E D I : Type} [Fintype V] [Fintype A] [Fintype E]
    [Fintype D] [Fintype I] {L : Slots.Layout V A E D} {p q : ℕ}
    (hv : L.Valid (fun _ => (2:ℝ)^p) ((2:ℝ)^q))
    (src : I ↪ Idx A E D) (dst : I ↪ V × Loc p q)
    (ho : ∀ i, (dst i).1 = L.owner (src i))
    (ha : ∀ i, auxiliary (dst i).2 = L.isAux (src i)) :
    ∃ e : Wiring L p q, ∀ i, e.index (src i) = dst i := by
  classical
  obtain ⟨e⟩ := wiring_exists L p q hv
  let g : V × Loc p q → V × Bool := fun j => (j.1, auxiliary j.2)
  obtain ⟨σ, hs, hd⟩ := permute_fibers g (src.trans e.index.toEmbedding) dst (by
    intro i
    exact Prod.ext ((ho i).trans (e.owner (src i)).symm)
      ((ha i).trans (e.aux (src i)).symm))
  refine ⟨⟨e.index.trans σ, ?_, ?_⟩, ?_⟩
  · intro i
    exact (congrArg Prod.fst (hs (e.index i))).trans (e.owner i)
  · intro i
    exact (congrArg Prod.snd (hs (e.index i))).trans (e.aux i)
  · exact hd

end PathPrinting.Physical
