module

public import PathPrinting.ReadoutLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Forest
open Slots
open scoped GraphFlow
variable {V X : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a w : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X}

def WalkReadout.Shape (L : WalkReadout V X) (G : SimpleGraph V) (c : V → ℕ) :=
  L.G ≤ G ∧ L.c = c ∧ L.α ≠ 0 ∧ ∃ q : ℕ, L.h = 2^q

/-- These properties are guaranteed by the address alone. In particular
neither a response accuracy event nor a well-formed DFS stack is needed. -/
theorem ClockReading.shape (z : ClockReading p a c T X μ w) : z.readout.Shape G c := by
  have hs : Slots.scale ≠ (0:ℝ) := by unfold Slots.scale; positivity
  cases z with
  | scale i j => exact ⟨le_rfl,rfl,hs,i.val,rfl⟩
  | root u σ j h => exact ⟨G.deleteEdges_le _,rfl,hs,h.dyadic⟩
  | @test _ F A l i =>
    rcases i with t | ⟨i,⟨e,x,y⟩ | ⟨j,f,x,y⟩⟩
    · exact ⟨l.subgraph,l.capacity,one_ne_zero,A.b,rfl⟩
    · exact ⟨(F.deleteEdges_le _).trans l.subgraph,l.capacity,one_ne_zero,A.b,rfl⟩
    · refine ⟨l.subgraph,l.capacity,hs,?_⟩
      change ∃ q : ℕ, A.size j f = 2^q
      cases f
      · exact ⟨j.val,rfl⟩
      · exact ⟨2+j.val,(pow_add 2 2 j.val).symm⟩
  | @label _ F A l q i h =>
    rcases i with t | ⟨i,j⟩
    · exact ⟨l.subgraph,l.capacity,one_ne_zero,A.b,rfl⟩
    · exact ⟨h.subgraph.trans l.subgraph,l.capacity,one_ne_zero,A.b,rfl⟩
  | @edge _ F A l i => exact ⟨l.subgraph,l.capacity,hs,i.2.1.val,rfl⟩

end PathPrinting.Forest
