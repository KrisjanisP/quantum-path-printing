module

public import PathPrinting.ProbeRecipe
public import PathPrinting.GuardRecipe
public import PathPrinting.SeedHead
public import PathPrinting.StreamPower

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash SeedWalk CutPlan Terminal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} (p : G.Walk s t)
  (T a : ℕ) (c : V → ℕ) (f : V ↪ Bits (Direction.width (Fintype.card V)))
  (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V))

theorem desk_recipe (x : Desk V T a) :
    Seeded (WalkDraw V) (CurrentPair (Fintype.card V) a) ((atDesk p T a c f e g).step x) := by
  apply Scribe.Retry.seeded_step
  · intro z
    simp only [atDesk,Meter.writer]
    apply Builds.send
    exact root_recipe _ _ _ _ _ _ _
  · intro z w y
    exact Meter.tick_recipe _ _ _ _ _

theorem writer_recipe (x : StreamState V a) :
    Seeded (WalkDraw V) (CurrentPair (Fintype.card V) (a+2)) (writerStep p a c f e g x) := by
  simp only [writerStep]
  apply Scribe.seeded_branch
  · apply Builds.send
    exact scale_recipe _ _ _ _ _ _ _
  · intro i y
    exact desk_recipe p i.val (a+2) c f e g y

/-- Every state, including those outside the good histories, admits
a decision procedure with the specified walk requests and invoice. -/
theorem stream_recipe (hr : G.Reachable s t) (x : StreamState V a) :
    Seeded (WalkDraw V) (CurrentPair (Fintype.card V) (a+2)) (streamStep hr a c x) := by
  simp only [streamStep]
  split
  · exact writer_recipe _ _ _ _ _ _ _
  · exact .inl (Builds.ret _ _)

end PathPrinting.Forest
