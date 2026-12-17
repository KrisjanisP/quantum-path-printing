module

public import PathPrinting.WireForce
public import PathPrinting.CoreWitness

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph

variable {V : Type*} {H : SimpleGraph V} {K : Set V} {a b c d : V}
    {p : H.Walk a b} {q : H.Walk c d}

/-- Use edge sets as unoriented names, so parallel subdivided paths
between the same two kept vertices are counted separately. -/
def traceOf (p : H.Walk a b) : Set (Sym2 V) := {e | e ∈ p.edges}

def wires (H : SimpleGraph V) (K : Set V) : Set (Set (Sym2 V)) :=
  {F | ∃ (a b : V) (p : H.Walk a b), Segment K p ∧ traceOf p = F}

@[simp] theorem trace_reverse (p : H.Walk a b) : traceOf p.reverse = traceOf p := by
  ext e
  simp [traceOf]

theorem Segment.reverse (h : Segment K p) : Segment K p.reverse :=
  ⟨h.1.reverse,h.2.1.symm,h.2.2.2.1,h.2.2.1,
    fun z hz hk => (h.2.2.2.2 z (by simpa using hz) hk).symm⟩

theorem Segment.wire (h : Segment K p) : traceOf p ∈ wires H K := ⟨_,_,p,h,rfl⟩

theorem Segment.mouth (h : Segment K p) : (a,p.snd) ∈ mouths H K :=
  ⟨h.2.2.1,Walk.adj_snd (Walk.not_nil_of_ne h.2.1)⟩

theorem ends_eq (he : p.support = q.support) : a = c ∧ b = d := by
  constructor
  · simpa [List.head?_eq_some_head] using congrArg List.head? he
  · simpa [List.getLast?_eq_some_getLast] using congrArg List.getLast? he

theorem trace_eq (he : p.support = q.support) : traceOf p = traceOf q := by
  obtain ⟨rfl,rfl⟩ := ends_eq he
  rw [Walk.ext_support he]

attribute [local instance] Classical.propDecidable

theorem Segment.same_mouth [Fintype V] (hk : ∀ v, v ∉ K → H.degree v ≤ 2)
    (hp : Segment K p) (hq : Segment K q) (he : (a,p.snd) = (c,q.snd)) :
    traceOf p = traceOf q := by
  obtain ⟨rfl,h⟩ := Prod.mk.inj he
  exact trace_eq (hp.forced hk hq h)

theorem unkept [Fintype V] (H : SimpleGraph V) (s t : V) :
    ∀ v, v ∉ kept H s t → H.degree v ≤ 2 :=
  fun _ hn => Nat.le_of_not_gt fun h => hn (Or.inr (Or.inr h))

end PathPrinting.Blocks
