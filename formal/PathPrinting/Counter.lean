module

public import PathPrinting.Checkpoint
public import PathPrinting.AllCuts
public import PathPrinting.AllHits

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Finset
open scoped Classical
variable {V I : Type} [Fintype V] {G : SimpleGraph V} (Q : CutPlan G)

/-- Sum over all hits on the original route, with multiplicity,
regardless of which positions were later disabled. -/
def envelope (σ : Q.Seeds) :=
  ∑ k : Fin (Q.m+1), (Q.H k:ℝ) * (1 + Q.multiplicity σ k)

omit [Fintype V] in
lemma envelope_nonneg (σ : Q.Seeds) : 0 ≤ Q.envelope σ :=
  sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg zero_le_one (Q.multiplicity_nonneg σ k))

/-- All canonical route-bearing zones at a given level. Each anchor
uses the deletions determined by its own branch. -/
def levelZones (σ : Q.Seeds) (k : Fin (Q.m+1)) : Finset (Finset V) := by
  classical
  exact Q.route.support.toFinset.image fun x => zone (Q.graph σ x k) x

def fullCounter (σ : Q.Seeds) :=
  ∑ k : Fin (Q.m+1), Q.H k * (Q.levelZones σ k).card

namespace Entries
variable {Q} {σ : Q.Seeds} (E : Q.Entries σ I)

def Complete : Prop :=
  ∀ k : Fin (Q.m+1), ∀ x ∈ Q.route.support, ∃ i,
    E.level i = k ∧ (Q.graph σ x k).Reachable x (E.pin i)

variable [Fintype I]

def layer (k : Fin (Q.m+1)) := univ.filter fun i => E.level i = k

omit [Fintype V] in
lemma group_counter : E.counter = ∑ k : Fin (Q.m+1), Q.H k * (E.layer k).card := by
  calc
    E.counter = ∑ k : Fin (Q.m+1), ∑ i ∈ E.layer k, Q.H (E.level i) := by
      simp_rw [layer,sum_filter]
      rw [sum_comm]
      simp [counter]
    _ = _ := by
      apply sum_congr rfl
      intro k _
      rw [show (∑ i ∈ E.layer k, Q.H (E.level i)) = ∑ _i ∈ E.layer k, Q.H k from
        sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])]
      simp [mul_comm]

lemma layer_count (k : Fin (Q.m+1)) :
    ((E.layer k).image E.vertices).card = (E.layer k).card := by
  apply card_image_of_injOn
  intro i hi j hj h
  apply E.unique i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  apply (mem_zone _ _ _).mp
  change E.pin j ∈ E.vertices i
  rw [h]
  exact (mem_zone _ _ _).mpr Reachable.rfl

lemma layer_subset (k : Fin (Q.m+1)) :
    (E.layer k).image E.vertices ⊆ Q.levelZones σ k := by
  classical
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  exact mem_image.mpr ⟨E.pin i,List.mem_toFinset.mpr (E.route i),
    by simp only [vertices,net,(mem_filter.mp hi).2]⟩

theorem partial_counter : E.counter ≤ Q.fullCounter σ := by
  rw [E.group_counter]
  apply sum_le_sum
  intro k _
  apply Nat.mul_le_mul_left
  rw [← E.layer_count]
  exact card_le_card (E.layer_subset k)

/-- Any two complete traversals on the same cut word have identical
counter totals, even with different pins, checkpoints and tag replies. -/
theorem complete_counter (h : E.Complete) : E.counter = Q.fullCounter σ := by
  classical
  rw [E.group_counter]
  apply sum_congr rfl
  intro k _
  have he : (E.layer k).image E.vertices = Q.levelZones σ k := by
    refine Subset.antisymm (E.layer_subset k) ?_
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨i,hi,hr⟩ := h k x (List.mem_toFinset.mp hx)
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,?_⟩
    unfold vertices net
    rw [hi,← Q.graph_eq σ _ hr,zone_congr hr]
  rw [← he,E.layer_count]

theorem counter_le (hQ : Q.Valid) (hdec : ∀ i < Q.m, Q.h (i+1) ≤ Q.h i) :
    (E.counter:ℝ) ≤ Q.envelope σ := by
  rw [E.group_counter,Nat.cast_sum]
  apply sum_le_sum
  intro k _
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr
    (Q.entries_le hQ hdec σ E k)).trans (Q.all_hits hQ σ k)) (Nat.cast_nonneg _)

end Entries
end PathPrinting.Forest.CutPlan
