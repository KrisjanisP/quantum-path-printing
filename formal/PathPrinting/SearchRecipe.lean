module

public import PathPrinting.WalkDraw
public import PathPrinting.RevealPair
public import PathPrinting.QueryProduct
public import PathPrinting.SingleLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open SimpleGraph MeasureTheory Confidence Schedule
open scoped PathPrinting.GraphFlow Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

set_option synthInstance.maxSize 512

abbrev Transcript (n k : ℕ) :=
  (Q.FreshTest k → Fin n → Bool) × (Q.FreshRow → Fin k → Option G.edgeSet)

def display (n k : ℕ) (d : Q.Transcript n k) : Q.Observations k × Q.Samples :=
  (estimate n (padSlots false d.1),padSlots none d.2)

theorem display_left {n k : ℕ} (d : Q.Transcript n k) (i : Q.FreshTest k) :
    (Q.edgeMenu n k).read (.inl i) (Q.display n k d) = meanOf (d.1 i) := rfl

theorem display_right {n k : ℕ} (d : Q.Transcript n k) (j : Q.FreshRow) (t : Fin k) :
    (Q.edgeMenu n k).read (.inr (j,t)) (Q.display n k d) = d.2 j t := by
  change padSlots none d.2 j t.val = d.2 j t
  simp [padSlots,t.isLt]

def drawLaw (n k : ℕ) : (i : (Q.edgeMenu n k).Index) → PMF ((Q.edgeMenu n k).Answer i)
  | .inl t => meanLaw (Q.mean t.2) (Q.mean_range t.2) n
  | .inr (j,_) => Q.pmf j.2

theorem draw_allowed (n k : ℕ) (i : (Q.edgeMenu n k).Index) :
    WalkDraw V _ (Q.drawLaw n k i) ((Q.edgeMenu n k).price i) := by
  rcases i with t | ⟨j,r⟩
  · exact .test Q t.2 n
  · exact .edge Q j.2

variable [MeasurableSpace (Option G.edgeSet)] [MeasurableSingletonClass (Option G.edgeSet)]

theorem edge_fresh (n k : ℕ) :
    let m := ((Q.freshLaw k).map (Q.takeQuery n k)).toPMF
    ∀ i, Fresh (WalkDraw V) (Q.edgeMenu n k) m (Q.display n k) i ∧
      Dialogue.marginal (Q.edgeMenu n k) m (Q.display n k) i = Q.drawLaw n k i := by
  let a := fun i : Q.FreshTest k => bitsLaw (Q.mean i.2) (Q.mean_range i.2) n
  let b := fun j : Q.FreshRow => Q.pmf j.2
  let m := ((Q.freshLaw k).map (Q.takeQuery n k)).toPMF
  have hw (d : Q.Transcript n k) :
      m d = (∏ i, a i (d.1 i)) * ∏ j, ∏ t, b j (d.2 j t) := Q.query_prob n k d
  have hl := left_resample (m := m) a (fun z => ∏ j, ∏ t, b j (z j t)) hw
  have hr := right_resample (m := m) b (fun z => ∏ i, a i (z i)) hw
  intro _
  rintro (i | ⟨j,t⟩)
  · have hi (x : Fin n → Bool) (d : Q.Transcript n k) :
        (Q.edgeMenu n k).read (.inl i) (Q.display n k (setLeft i x d)) = meanOf x := by
      rw [display_left]; simp [setLeft]; rfl
    refine ⟨⟨_,a i,setLeft i,meanOf,.test Q i.2 n,hl i,hi,?_⟩, Dialogue.marginal_eq (hl i) hi⟩
    · rintro (i'|⟨j,t⟩) hi x d
      · have hn : i' ≠ i := fun h => hi (congrArg Sum.inl h)
        rw [display_left,display_left]
        simp only [setLeft,Function.update_of_ne hn]
        rfl
      · rw [display_right,display_right]
        rfl
  · have hi (x : Option G.edgeSet) (d : Q.Transcript n k) :
        (Q.edgeMenu n k).read (.inr (j,t)) (Q.display n k (setRight j t x d)) = id x := by
      rw [display_right]; simp [setRight]; rfl
    refine ⟨⟨_,b j,setRight j t,id,?_,hr j t,hi,?_⟩,
      (Dialogue.marginal_eq (hr j t) hi).trans (PMF.map_id _)⟩
    · change WalkDraw V (Option G.edgeSet) ((b j).map id) (steps (longClock j.2.1) 17)
      rw [PMF.map_id]; exact .edge Q j.2
    · rintro (i|⟨j',t'⟩) hj x d
      · rw [display_left,display_left]
        rfl
      · rw [display_right,display_right]
        exact setRight_other (fun h => hj (congrArg Sum.inr h)) x d

theorem edge_exposes (n k : ℕ) :
    Exposes (WalkDraw V) (Q.edgeMenu n k)
      ((Q.freshLaw k).map (Q.takeQuery n k)).toPMF (Q.display n k) :=
  fun i => .inr (Q.edge_fresh n k i).1

theorem strategy_recipe {A : Type} {n k : ℕ} {f : Q.Computation k (A × ℕ)}
    (h : Q.Strategy n k f (fun e ω => (f e ω).2)) :
    Builds (WalkDraw V) (Q.queryLaw n k f) := by
  have he := h.tree.demand (Q.edge_exposes n k)
  exact he

/-- First-edge search can request single rows and flagged draws on
demand. Repeated addresses refer to one cell within this invocation. -/
theorem first_recipe (δ : ℝ) (x y : V) :
    Builds (WalkDraw V) (Q.firstCall δ x y) :=
  Q.strategy_recipe (n := Q.scanTrials δ) (k := Q.freshDraws δ)
    (Q.first_strategy δ x y)

end PathPrinting.Forest.Search
