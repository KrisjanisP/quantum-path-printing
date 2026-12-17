module

public import PathPrinting.PortRace
public import PathPrinting.FrameData
public import PathPrinting.PrintAccess

@[expose] public section
namespace PathPrinting.Electrical
open SimpleGraph Physical

variable {V I : Type} {D : SimpleGraph V} {a : Fetch V I} {f : V → V → I}

/-- Stronger than `Represents`: each surviving neighbor has just its
original slot. The indexing function is for the proof, not a lookup API. -/
def Numbering (D : SimpleGraph V) (a : Fetch V I) (f : V → V → I) : Prop :=
  ∀ x i y, a x i = some y ↔ D.Adj x y ∧ i = f x y

theorem Numbering.list {p : ℕ} (L : Lists D p) : Numbering D L.neighbor L.atPort := L.spec

theorem Numbering.ports {p : ℕ} (P : Ports D p) : Numbering D (slotFetch P) P.atPort :=
  P.lists.spec

theorem Numbering.matrix (test : V → V → Bool) (ht : ∀ x y, D.Adj x y ↔ test x y = true) :
    Numbering D (matrixFetch test) (fun _ y => y) := by
  intro x i y
  by_cases h : i = y
  · subst i; simp [matrixFetch,ht]
  · simp [matrixFetch,h]

theorem Numbering.represents (h : Numbering D a f) : Represents D a := by
  intro x y
  simp [h x]

variable [DecidableEq V]

theorem Numbering.delete (h : Numbering D a f) (e : Sym2 V) :
    Numbering (D.deleteEdges {e}) (Runner.remove a e) f := by
  intro x i y
  simp only [Runner.remove,filteredFetch,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨z,ha,he⟩
    obtain ⟨hz,hi⟩ := (h x i z).mp ha
    split at he
    next hk =>
      have : z = y := Option.some.inj he
      subst z
      exact ⟨by simpa using And.intro hz (of_decide_eq_true hk),hi⟩
    · contradiction
  · rintro ⟨hy,hi⟩
    have ht : D.Adj x y ∧ s(x,y) ≠ e := by simpa using hy
    exact ⟨y,(h x i y).mpr ⟨ht.1,hi⟩,by simp [ht.2]⟩

theorem Numbering.stack (h : Numbering D a f) (l : List (Spool.Frame V I)) :
    Numbering (Spool.graph D l) (Spool.access a l) f := by
  induction l with
  | nil => exact h
  | cons r l ih => exact ih.delete (Spool.key r.edge)

theorem Numbering.locate_edge (h : Numbering D a f) {l : List I} (hl : ∀ i, i ∈ l)
    {x y : V} (he : D.Adj x y) :
    locate l a (some (x,y)) = some ⟨x,f x y,y⟩ := by
  let ok := fun i => decide (a x i = some y)
  have ho : (l.find? ok).isSome := List.find?_isSome.mpr
    ⟨f x y,hl _,decide_eq_true ((h _ _ _).mpr ⟨he,rfl⟩)⟩
  cases hj : l.find? ok with
  | none => simp [hj] at ho
  | some i =>
    have hi := ((h x i y).mp (of_decide_eq_true (List.find?_some (p := ok) hj))).2
    subst i
    exact congrArg (Option.map (fun j => Arrow.mk x j y)) hj

end PathPrinting.Electrical
