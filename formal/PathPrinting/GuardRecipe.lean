module

public import PathPrinting.SearchRecipe
public import PathPrinting.LabelRecipe
public import PathPrinting.PrepRecipe

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Meter

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  (D : Meter Q r L)

theorem edge_recipe (i : ℕ) (K : SimpleGraph V) (x : V) (P : Sym2 V → Bool) (a b : V) :
    Builds (WalkDraw V) (D.edge i K x P a b) := by
  let _ : MeasurableSpace (Option K.edgeSet) := ⊤
  exact ((D.device i K x P).first_recipe D.δ a b).send (fun z => z.bind Prod.snd)

theorem estimate_recipe (i : ℕ) (K : SimpleGraph V) (x : V) :
    Builds (WalkDraw V) (D.estimate i K x) := by
  let _ : MeasurableSpace (Option K.edgeSet) := ⊤
  simp only [estimate]
  apply Builds.send
  exact Search.first_recipe _ _ _ _

theorem prepare_recipe (s : Stack r L) (A : Q.Stamps) (x y : V) :
    Builds (WalkDraw V) (D.prepare s A x y) := by
  simp only [prepare]
  apply Q.prep_recipe
  · intro j; exact D.edge_recipe _ _ _ _
  · intro j; exact D.edge_recipe _ _ _ _

theorem boundary_recipe (s : Stack r L) (A : Q.Stamps) (x : V) :
    Builds (WalkDraw V) (D.boundary s A x) := by
  unfold boundary
  split
  · exact Builds.ret _ _
  · split
    · exact D.edge_recipe _ _ _ _ _ _
    · apply Builds.seq
      · exact Search.read_recipe _ _ _ _ _
      intro reply
      split
      · exact Builds.ret _ _
      · exact D.edge_recipe _ _ _ _ _ _

theorem choose_recipe (s : Stack r L) (A : Q.Stamps) (x : V) (out : Option (V × V)) :
    Builds (WalkDraw V) (D.chooseCode s A x out) := by
  rcases out with _|⟨u,v⟩
  · exact Builds.ret _ _
  · simp only [chooseCode]
    split
    · apply Builds.seq (D.estimate_recipe _ _ _)
      intro U
      apply Builds.seq (D.estimate_recipe _ _ _)
      intro B
      exact Search.code_recipe _ _ _ _ _ _ _ _
    · exact Builds.ret _ _

theorem step_recipe (b : Q.Control r L) : Builds (WalkDraw V) (D.step b) := by
  rcases b with ⟨phase,s,A,x⟩
  cases phase with
  | enter =>
    rw [step]
    split
    · exact Builds.ret _ _
    split
    · unfold descend
      apply Builds.seq (D.boundary_recipe _ _ _)
      intro e
      apply Builds.seq (D.prepare_recipe _ _ _ _)
      intro b
      apply Builds.send
      exact D.choose_recipe _ _ _ _
    · exact Builds.ret _ _
  | back =>
    rcases s with _ | ⟨⟨_ | _ | n,tag⟩,s⟩
    · exact Builds.ret _ _
    · exact Builds.ret _ _
    · exact Builds.ret _ _
    · rw [step,sibling]
      apply Builds.seq (D.boundary_recipe _ _ _)
      intro e
      apply Builds.send
      exact D.edge_recipe _ _ _ _ _ _

theorem guard_recipe (B : ℕ) (w : Bool) (x : Q.Control r L) (n : ℕ) :
    Builds (WalkDraw V) (D.guard B w x n) := by
  simp only [guard]
  split
  · exact (D.step_recipe x).send _
  · exact Builds.ret _ _

theorem tick_recipe (lim : Limits) (B : ℕ) (w : Bool) (z : Option (Cell V lim B)) :
    Builds (WalkDraw V) (D.tick lim B w z) := by
  rw [tick]
  split
  · exact Builds.ret _ _
  · exact (D.guard_recipe _ _ _ _).send _

end PathPrinting.Forest.CutPlan.Meter
