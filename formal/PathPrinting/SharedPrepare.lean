module

public import PathPrinting.SharedCount
public import PathPrinting.SharedOverload
public import PathPrinting.PaidPrepare

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : CutPlan G)

def countPoolSize (B N n : ℕ) := 1 + n*(Fintype.card V*N*B+1)

def prepPoolSize (B N : ℕ) :=
  let single := countPoolSize (V := V) B N (Q.N^16+1)
  let joint := countPoolSize (V := V) B N (Q.L*Q.N^16)
  (2^Q.L * (1 + Q.L*(single*B))) * (B+joint)

/-- Drop just the auxiliary sum of call counts before the joint scan.
The conditional law still keeps the disabled set and the whole price. -/
theorem prep_shared {P : Pricing} {B N : ℕ} (x y : V) (i : ℕ) (A : Q.Stamps)
    (single : Fin Q.L → V → V → Paid (Option (V × V)))
    (joint : Finset (Fin Q.L) → V → V → Paid (Option (V × V)))
    (hs : ∀ j a b, Shared P (single j a b) B N)
    (hj : ∀ D a b, Shared P (joint D a b) B N) :
    Shared P (Q.prepCall x y i A single joint) B (Q.prepPoolSize B N) := by
  let g := fun j => countCall (single j) y (Q.N^16+1) x
  let k := fun S : Finset (Fin Q.L) =>
    let D := Q.marked A i ∪ S
    (countCall (joint D) y (Q.L*Q.N^16) x).send (fun z => (Q.mark A i D, 1+z.1))
  have ho := overload_shared (ask := g) (fun j => count_shared (hs j) y (Q.N^16+1) x)
    (Q.N^16) (List.finRange Q.L)
  rw [List.length_finRange] at ho
  have hk : ∀ S, Shared P (k S) B (countPoolSize (V := V) B N (Q.L*Q.N^16)) := by
    intro S
    exact (count_shared (hj (Q.marked A i ∪ S)) y (Q.L*Q.N^16) x).send _
  have h := ho.seq hk
  rw [Paid.seq_send] at h
  exact h

end PathPrinting.Forest.CutPlan
