module

public import PathPrinting.Encoding
public import PathPrinting.Lookup

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {F : SimpleGraph V} {r L : ℕ} (A : Search F)

inductive TaskShape (A : Search F) (f : V ↪ Bits r) : LabelTask V r → Type
  | forward (u v : V) (seed : Seed r) (j : Fin (r+1)) :
      TaskShape A f ⟨F.deleteEdges {s(u,v)}, v, bucketAt f A.c seed j, Set.univ⟩
  | empty (seed : Seed r) (j : Fin (r+1)) :
      TaskShape A f ⟨F, A.root, bucketAt f A.c seed j, ∅⟩
  | lookup (seed : Seed r) (j : Fin (r+1)) (k : ℕ) :
      TaskShape A f ⟨F, A.root, byRank f, {y | (bucketAt f A.c seed j y).val = k}⟩
  | exceptRank (seed : Seed r) (j : Fin (r+1))
      (k z : Fin (2^r)) :
      TaskShape A f ⟨F, A.root, byRank f,
        {y | (bucketAt f A.c seed j y).val = k.val ∧ (byRank f y).val ≠ z.val}⟩

omit [Fintype V] in
theorem TaskShape.subgraph {A : Search F} {q : LabelTask V r} {f : V ↪ Bits r}
    (h : A.TaskShape f q) : q.F ≤ F := by
  cases h with
  | forward => exact F.deleteEdges_le _
  | empty | lookup | exceptRank => exact le_rfl

def lookupShape (f : V ↪ Bits r) (τ : Fin L → Seed r) (a : Code r L)
    (i : Unit) : A.TaskShape f (A.lookupTask f τ a i) :=
  .lookup (τ a.pos) a.exponent a.index

def tagShape (f : V ↪ Bits r) (u v : V) (τ : Fin L → Seed r)
    (j : Fin (r+1)) (i : TagId r L) : A.TaskShape f (A.tagTask f u v τ j i) := by
  classical
  rcases i with ⟨i, _ | k | ⟨k,z⟩⟩
  · by_cases h : F.Adj u v
    · simpa only [tagTask, ite_eq_left h] using TaskShape.forward (A := A) (f := f) u v (τ i) j
    · simpa only [tagTask, ite_eq_right h] using TaskShape.empty (A := A) (f := f) (τ i) j
  · exact .lookup (τ i) j k.val
  · exact .exceptRank (τ i) j k z

end PathPrinting.Forest.Search
