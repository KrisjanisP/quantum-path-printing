module

public import PathPrinting.TimedTree
public import PathPrinting.FirstInvoice
public import PathPrinting.LabelInvoice

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open SimpleGraph Schedule
variable {V A I : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G) {r n k : ℕ}

/-- The two kinds of requests available to a first-edge call:
an estimate, or one draw of a flagged edge at a permitted slot. -/
def edgeMenu (n k : ℕ) : Menu (Q.Observations k × Q.Samples) where
  Index := Q.FreshTest k ⊕ Q.FreshRow × Fin k
  Answer := Sum.elim (fun _ => ℝ) (fun _ => Option G.edgeSet)
  read
    | .inl t => fun w => w.1 t
    | .inr (u,j) => fun w => w.2 u j.val
  price
    | .inl t => n * Q.testSteps t.2
    | .inr (u,_) => steps (longClock u.2.1) 17

def labelMenu (I : Type) (r n : ℕ) : Menu (Q.Reports I r) where
  Index := Q.LabelSlot I r
  Answer _ := ℝ
  read i e := e i
  price i := Q.slotPrice n i.2

variable {Q}

theorem Strategy.tree {f : Q.Computation k A} {c : Q.Computation k ℕ}
    (h : Q.Strategy n k f c) :
    Tree (Q.edgeMenu n k) (fun w => f w.1 w.2) (fun w => c w.1 w.2) := by
  induction h with
  | pure a => exact Tree.pure a
  | test q => exact Tree.ask (q := Q.edgeMenu n k) (.inl q)
  | draw u t ht => exact Tree.ask (q := Q.edgeMenu n k) (.inr (u,⟨t,ht⟩))
  | bind g d h hg ih ihg =>
    exact Tree.bind (fun a w => g a w.1 w.2) (fun a w => d a w.1 w.2) ih ihg
  | weaken _ h ih => exact ih.weaken (fun w => h w.1 w.2)

omit [Fintype V] in
theorem Reads.tree {f : Q.Reports I r → A} {c : Q.Reports I r → ℕ}
    (h : Q.Reads I r n f c) : Tree (Q.labelMenu I r n) f c := by
  induction h with
  | pure a => exact Tree.pure a
  | test i j => exact Tree.ask (q := Q.labelMenu I r n) (i,j)
  | bind g d h hg ih ihg => exact Tree.bind g d ih ihg
  | weaken _ h ih => exact ih.weaken h

theorem timed_first (Q : Search G) (δ : ℝ) (x y : V) (M : ℕ) :
    let k := Q.freshDraws δ
    let c := Q.firstBill δ x y
    Tree (Q.edgeMenu (Q.scanTrials δ) k)
      (fun w => if c w.1 w.2 ≤ M then (some (Q.run w.1 w.2 x y),c w.1 w.2) else (none,M))
      (fun w => min (c w.1 w.2) M) :=
  (Q.first_strategy δ x y).tree.interrupt M

omit [Fintype V] in
theorem Reads.timed {f : Q.Reports I r → A} {c : Q.Reports I r → ℕ}
    (h : Q.Reads I r n f c) (M : ℕ) :
    let d := h.invoice.choose
    Tree (Q.labelMenu I r n)
      (fun w => if d w ≤ M then (some (f w),d w) else (none,M))
      (fun w => min (d w) M) :=
  h.invoice.choose_spec.1.tree.interrupt M

end PathPrinting.Forest.Search
