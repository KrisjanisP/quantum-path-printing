module

public import PathPrinting.PortLabel
public import PathPrinting.SortPublic

@[expose] public section
namespace PathPrinting.Electrical
open SimpleGraph Physical Forest Paid

/-- In the reference orientation of a live occurrence: the edge, its
tail slot and its head slot. The two slots have the original numbering. -/
abbrev Stamped {V : Type} (D : SimpleGraph V) (I : Type) := D.edgeSet × I × I

namespace Stamped
variable {V I : Type} {D : SimpleGraph V}

def choose (s : Stamped D I) (b : Bool) : Badged D I :=
  ((s.1,b),if b then s.2.1 else s.2.2)

noncomputable def emit (z : Badged D I) : Arrow V I :=
  let w := direction D z.1
  ⟨w.1,z.2,w.2⟩

/-- These two indexing maps are for specifying the pushforwards only. -/
noncomputable def tag (f : V → V → I) (e : D.edgeSet) : Stamped D I :=
  let x := (Search.net D).tail e
  let y := (Search.net D).head e
  (e,f x y,f y x)

noncomputable def index (f : V → V → I) (s : Contender D) :=
  f (direction D s).1 (direction D s).2

noncomputable def mark (f : V → V → I) (s : Contender D) : Badged D I := (s,index f s)

theorem choose_tag (f : V → V → I) (e : D.edgeSet) (b : Bool) :
    choose (tag f e) b = mark f (e,b) := by cases b <;> rfl

theorem locate_mark [DecidableEq V] {a : Fetch V I} {f : V → V → I} {l : List I}
    (h : Numbering D a f) (hl : ∀ i, i ∈ l) (s : Option (Contender D)) :
    (s.map (mark f)).map emit = locate l a (s.map (direction D)) := by
  cases s with
  | none => rfl
  | some z =>
    have he : D.Adj (direction D z).1 (direction D z).2 := by
      rw [← SimpleGraph.mem_edgeSet,← direction_edge z]
      exact z.1.property
    exact (h.locate_edge hl he).symm

end Stamped

variable {V I : Type} [Fintype V]

/-- The source of measurements is separate from the selection
controller. On an edge it supplies both slot numbers; null has no payload. -/
abbrev Feed (V I : Type) [Fintype V] :=
  ∀ (D : SimpleGraph V), Dial V → V → V → ℕ → PMF (Option (Stamped D I))

def Reads (F : Feed V I) (D : SimpleGraph V) (f : V → V → I) :=
  ∀ (C : Dial V) (x y : V) (H : ℕ),
    F D C x y H = (bandEdges C.P C.c H C.i D x y).map (Option.map (Stamped.tag f))

namespace Dial
variable (C : Dial V) (D : SimpleGraph V) (x y : V)

noncomputable def pickUp (F : Feed V I) (H fee : ℕ) : Paid (Option (Stamped D I)) :=
  (F D C x y H).map fun z => (z,fee)

theorem pickUp_eq {F : Feed V I} {f : V → V → I} (h : Reads F D f) (H fee : ℕ) :
    C.pickUp D x y F H fee =
      Paid.send ((bandEdges C.P C.c H C.i D x y).map fun z => (z,fee))
        (Option.map (Stamped.tag f)) := by
  rw [pickUp,h C x y H,send,PMF.map_comp,PMF.map_comp]
  rfl

end Dial
end PathPrinting.Electrical
