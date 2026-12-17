module

public import PathPrinting.Recovery

@[expose] public section

open Finset

namespace PathPrinting.Recovery

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

def skipped (p : ι → Option ι) (coded : ι → Prop) [DecidablePred coded]
    (v : ι) : Finset ι :=
  univ.filter (fun i => p i = some v ∧ ¬ coded i)

lemma fiber_bound (p par : ι → Option ι) (coded : ι → Prop) [DecidablePred coded]
    (S F : ℕ)
    (hskip : ∀ v, (skipped p coded v).card ≤ S)
    (hfan : ∀ u, (univ.filter fun i => par i = some u).card ≤ F)
    (hcover : ∀ i v, p i = some v →
      par i = some v ∨ ∃ u ∈ skipped p coded v, par i = some u) :
    ∀ v, (univ.filter fun i => p i = some v).card ≤ (1 + S) * F := by
  intro v
  let parents := insert v (skipped p coded v)
  let children := fun u => univ.filter (fun i => par i = some u)
  have hsub : (univ.filter fun i => p i = some v) ⊆ parents.biUnion children := by
    intro i hi
    have hp := (mem_filter.mp hi).2
    rcases hcover i v hp with hv | ⟨u, hu, hp⟩
    · exact mem_biUnion.mpr ⟨v, mem_insert_self _ _, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
    · exact mem_biUnion.mpr ⟨u, mem_insert_of_mem hu, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
  calc
    (univ.filter fun i => p i = some v).card ≤ (parents.biUnion children).card :=
      card_le_card hsub
    _ ≤ parents.card * F := card_biUnion_le_card_mul _ _ _ (fun u _ => hfan u)
    _ ≤ (1 + S) * F := Nat.mul_le_mul_right F (by
      calc
        parents.card ≤ (skipped p coded v).card + 1 := card_insert_le _ _
        _ ≤ 1 + S := by simpa [Nat.add_comm] using Nat.add_le_add_right (hskip v) 1)

lemma skipped_total [Fintype κ] [DecidableEq κ] (p : ι → Option ι)
    (coded : ι → Prop) [DecidablePred coded] (level : ι → κ) (s : ℕ)
    (hlevel : ∀ v k, ((skipped p coded v).filter fun i => level i = k).card ≤ s) :
    ∀ v, (skipped p coded v).card ≤ Fintype.card κ * s := by
  intro v
  let parts := fun k => (skipped p coded v).filter (fun i => level i = k)
  have hsub : skipped p coded v ⊆ univ.biUnion parts := by
    intro i hi
    exact mem_biUnion.mpr ⟨level i, mem_univ _, mem_filter.mpr ⟨hi, rfl⟩⟩
  calc
    (skipped p coded v).card ≤ (univ.biUnion parts).card := card_le_card hsub
    _ ≤ univ.card * s := card_biUnion_le_card_mul _ _ _ (fun k _ => hlevel v k)
    _ = Fintype.card κ * s := by simp

end PathPrinting.Recovery
