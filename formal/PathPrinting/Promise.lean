module

public import PathPrinting.Count
public import PathPrinting.GraphDeletion

@[expose] public section
noncomputable section
namespace PathPrinting.GraphFlow
open SimpleGraph Flow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
attribute [local instance] Classical.propDecidable

/-- On a connected pair of distinct vertices this identifies the resistance
as the largest positive threshold passed by the unit-voltage test. -/
def IsResistance (G : SimpleGraph V) (x y : V) (r : ℝ) : Prop :=
  0 < r ∧ ResistanceGE G x y r ∧ ∀ L, ResistanceGE G x y L → L ≤ r

lemma electric_resistance (N : Net V G.edgeSet) (hN : IsOrientation G N)
    (hxy : x ≠ y) {F : G.edgeSet → ℝ} (hf : Electric N x y F) :
    IsResistance G x y (energy F) := by
  have hr := energy_pos hf.1 hxy
  refine ⟨hr, (resistanceGE_iff G N hN hxy hr).mpr ?_, ?_⟩
  · intro z hz
    linarith [residual_identity hf hz, energy_nonneg (fun e => z e - F e)]
  · intro L hL
    by_cases h : 0 < L
    · exact (resistanceGE_iff G N hN hxy h).mp hL F hf.1
    · linarith

def costlyEdges (w : G.Walk x y) : Finset G.edgeSet :=
  Finset.univ.filter fun e => e.val ∈ w.edges ∧
    ResistanceGE (G.deleteEdges {e.val}) x y (w.length : ℝ)

/-- The promise stated using only undirected graph operations and voltages. -/
def DeletionCount (p : G.Walk x y) (β : ℝ) : Prop :=
  ∀ ⦃a b⦄ (w : G.Walk a b), w.IsSubwalk p → 0 < w.length →
    ∃ r, IsResistance G a b r ∧ β * r ≤ (costlyEdges w).card

theorem costlyEdges_eq (N : Net V G.edgeSet) (hN : IsOrientation G N)
    (w : G.Walk x y) (hw : w.IsPath) (hpos : 0 < w.length) :
    costlyEdges w = marks N w := by
  have hxy : x ≠ y := by
    intro h
    subst y
    exact (Nat.ne_of_gt hpos) (Walk.isPath_iff_nil.mp hw).length_eq_zero
  ext e
  simp only [costlyEdges, marks, Finset.mem_filter,
    resistanceGE_delete_iff G N hN hxy (show 0 < (w.length : ℝ) by exact_mod_cast hpos)]

theorem deletionCount_iff (N : Net V G.edgeSet) (hN : IsOrientation G N)
    (p : G.Walk x y) (hp : p.IsPath) (β : ℝ) :
    DeletionCount p β ↔ HereditaryMarkedCount G N p β := by
  have hne {a b : V} (w : G.Walk a b) (hw : w.IsSubwalk p) (hpos : 0 < w.length) : a ≠ b := by
    intro h
    subst b
    exact (Nat.ne_of_gt hpos) (Walk.isPath_iff_nil.mp (Walk.isPath_of_isSubwalk hw hp)).length_eq_zero
  constructor
  · intro H a b w hw hpos
    have hpath := Walk.isPath_of_isSubwalk hw hp
    obtain ⟨r, hr, hm⟩ := H w hw hpos
    obtain ⟨F, hf, _⟩ := exists_electric_le_path G N hN w hpath
    have hr' := electric_resistance N hN (hne w hw hpos) hf
    have he : r = energy F := le_antisymm (hr'.2.2 _ hr.2.1) (hr.2.2 _ hr'.2.1)
    rw [he, costlyEdges_eq N hN w hpath hpos] at hm
    exact ⟨F, hf, hm⟩
  · intro H a b w hw hpos
    obtain ⟨F, hf, hm⟩ := H w hw hpos
    refine ⟨energy F, electric_resistance N hN (hne w hw hpos) hf, ?_⟩
    rw [costlyEdges_eq N hN w (Walk.isPath_of_isSubwalk hw hp) hpos]
    exact hm

/-- The graph-only consequences of the promise in Theorem 2. In particular
the hypothesis does not choose an orientation or any current witnesses. -/
theorem shortest_and_resistance (p : G.Walk x y) (hp : p.IsPath) {β : ℝ}
    (hβ : 0 < β) (H : DeletionCount p β) :
    p.length = G.dist x y ∧
      ∀ ⦃a b⦄ (w : G.Walk a b), w.IsSubwalk p → 0 < w.length →
        ∃ r, IsResistance G a b r ∧ (w.length : ℝ) / r ≤ 1 + 32*(1+β)/β ∧
          β * r ≤ (costlyEdges w).card := by
  obtain ⟨N, hN⟩ := exists_orientation G
  obtain ⟨hs, hc⟩ := counting_expensive_deletions N hN p hp hβ ((deletionCount_iff N hN p hp β).mp H)
  refine ⟨hs, ?_⟩
  intro a b w hw hpos
  obtain ⟨r, hr, hm⟩ := H w hw hpos
  obtain ⟨F, hf, _, hl⟩ := hc w hw hpos
  have hab : a ≠ b := by
    intro h
    subst b
    exact (Nat.ne_of_gt hpos) (Walk.isPath_iff_nil.mp (Walk.isPath_of_isSubwalk hw hp)).length_eq_zero
  have hr' := electric_resistance N hN hab hf
  have he : r = energy F := le_antisymm (hr'.2.2 _ hr.2.1) (hr.2.2 _ hr'.2.1)
  exact ⟨r, hr, by rwa [he], hm⟩

end PathPrinting.GraphFlow
