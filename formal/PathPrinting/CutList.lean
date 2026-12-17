module

public import PathPrinting.PortMask

@[expose] public section
namespace PathPrinting.Electrical

/-- A list of endpoint pairs describing the edges removed from the base graph. -/
structure Cuts {V : Type} (G D : SimpleGraph V) where
  edges : List (V × V)
  spec : ∀ x y, D.Adj x y ↔
    G.Adj x y ∧ ∀ z ∈ edges, s(x,y) ≠ s(z.1,z.2)

namespace Cuts

variable {V I : Type} {G D : SimpleGraph V}

def root (G : SimpleGraph V) : Cuts G G where
  edges := []
  spec := by simp

theorem le (a : Cuts G D) : D ≤ G :=
  fun _ _ h => ((a.spec _ _).mp h).1

private theorem prepend_spec (a : Cuts G D) (z : V × V) (e : Sym2 V)
    (he : s(z.1,z.2) = e) (x y : V) :
    (D.deleteEdges {e}).Adj x y ↔
      G.Adj x y ∧ ∀ w ∈ z :: a.edges, s(x,y) ≠ s(w.1,w.2) := by
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, a.spec x y, ← he,
    List.forall_mem_cons]
  exact ⟨fun ⟨⟨hg, hs⟩, hz⟩ => ⟨hg, hz, hs⟩, fun ⟨hg, hz, hs⟩ => ⟨⟨hg, hs⟩, hz⟩⟩

def deletePair (a : Cuts G D) (z : V × V) : Cuts G (D.deleteEdges {s(z.1,z.2)}) where
  edges := z :: a.edges
  spec := by exact prepend_spec a z _ rfl

noncomputable def delete (a : Cuts G D) (e : Sym2 V) : Cuts G (D.deleteEdges {e}) where
  edges := Forest.namedEnds e :: a.edges
  spec := by exact prepend_spec a _ e (Forest.namedEnds_spec e)

theorem delete_length (a : Cuts G D) (e : Sym2 V) :
    (a.delete e).edges.length = a.edges.length + 1 := rfl

def stack (a : Cuts G D) : (l : List (Spool.Frame V I)) → Cuts G (Spool.graph D l)
  | [] => a
  | f :: l => (stack a l).deletePair (f.edge.src, f.edge.dst)

theorem stack_length (a : Cuts G D) (l : List (Spool.Frame V I)) :
    (a.stack l).edges.length = a.edges.length + l.length := by
  induction l with
  | nil => simp [stack]
  | cons f l ih => simp [stack, deletePair, ih, Nat.add_assoc]

def keep [DecidableEq V] (a : Cuts G D) (x y : V) : Bool :=
  a.edges.all (fun z => decide (s(x,y) ≠ s(z.1,z.2)))

theorem keeps [DecidableEq V] (a : Cuts G D) : Physical.Adapter.Keeps G D a.keep := by
  intro x y hg
  simp [keep, List.all_eq_true, a.spec x y, hg]

end Cuts
end PathPrinting.Electrical
