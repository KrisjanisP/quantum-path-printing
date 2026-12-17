module

public import PathPrinting.OuterTicks
public import PathPrinting.OuterDepth
public import PathPrinting.OuterTree
public import PathPrinting.OuterHard

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer.Engine
open Kruskal Electrical SimpleGraph Locality Balls Paid Portal

variable {V E : Type} [DecidableEq V] [Fintype V] {M : E → Type} {c : Engine V E M}
    {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
    {w b T A B : ℕ} {f g : Span p.length → ℝ} {δ ε C : ℝ} {Q : Pricing}

def Printed (G : SimpleGraph V) (s t : V) (z : Bool × List V) :=
  z.1 = true ∧ Shortest G s t z.2

omit [Fintype V] in
theorem Runs.execute (h : Runs c Q A B) (ht : ∀ e, c.limit e ≤ T) (k : ℕ) (s t : V) :
    Builds Q (c.execute T k s t) ∧ Bound (c.execute T k s t) (hard A B k) := by
  rw [execute_eq ht]
  exact ⟨(h.film k s t).1.send _,(h.film k s t).2.send _⟩

/-- Sum a separated family at each depth. The risk charges at most
one split and one middle per edge of the reference path. -/
theorem Reliable.execute (h : Reliable c p w f g δ ε) (ht : ∀ e, c.limit e ≤ T)
    (hl : 0 < p.length) (hb : p.length ≤ 2^b)
    (hc : ∀ S, Separate S → ∑ I ∈ S, (f+g) I ≤ C) :
    Meets (c.execute T (levels w b) s t) (Printed G s t)
      ((levels w b:ℝ)*C) (p.length*(δ+ε)) := by
  let I : Span p.length := ⟨0,p.length,hl,le_rfl⟩
  have hr := h.film (levels w b) 0 p.length hl.le le_rfl (levels_enough hb w I)
  rw [Walk.getVert_zero,Walk.getVert_length,Nat.sub_zero] at hr
  rw [execute_eq ht]
  change Ensures _ (fun z t' => Printed G s t z ∧ t' ≤ _) _
  refine hr.send ?_
  rintro z t ⟨⟨hs,hp⟩,hl⟩
  exact ⟨⟨hs,hp.print⟩,(Packed.layers (I := I) hl).cap hc⟩

end PathPrinting.Blocks.Outer.Engine
