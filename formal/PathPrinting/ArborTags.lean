module

public import PathPrinting.LabelInvoice

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search
open Hash Direction

variable {V : Type} [Fintype V] {K : SimpleGraph V} (Q : Search K) {r L : ℕ}

/-- In the first label test, always skip the supplied edge and start
on its far side. There is no diagonal fallback or adjacency test. -/
def forwardTask (f : V ↪ Bits r) (u v : V) (τ : Fin L → Seed r)
    (j : Fin (r+1)) (a : TagId r L) : LabelTask V r :=
  let b := bucketAt f Q.c (τ a.1) j
  match a.2 with
  | .inl _ => ⟨K.deleteEdges {s(u,v)},v,b,Set.univ⟩
  | .inr (.inl k) => ⟨K,Q.root,byRank f,{y | (b y).val = k.val}⟩
  | .inr (.inr (k,z)) =>
    ⟨K,Q.root,byRank f,{y | (b y).val = k.val ∧ (byRank f y).val ≠ z.val}⟩

omit [Fintype V] in
theorem forwardTask_eq (f : V ↪ Bits r) {u v : V} (τ : Fin L → Seed r)
    (j : Fin (r+1)) (h : K.Adj u v) :
    Q.forwardTask f u v τ j = Q.tagTask f u v τ j := by
  funext a
  rcases a with ⟨i,_ | _ | ⟨k,z⟩⟩ <;> simp only [forwardTask,tagTask,ite_eq_left h]

def forwardCall (δ : ℝ) (f : V ↪ Bits r) (τ : Fin L → Seed r) (u v : V)
    (U B : ℕ) : Paid (Option (Code r L)) :=
  let j := widthExp r (64*U)
  let n := Q.labelTrials (TagId r L) r δ
  Q.observedLabel (Q.forwardTask f u v τ j) n (fun e => encode j U B (Q.replies e))
    (Q.codeBill j U B n)

theorem forwardCall_eq (δ : ℝ) (f : V ↪ Bits r) (τ : Fin L → Seed r)
    {u v : V} (h : K.Adj u v) (U B : ℕ) :
    Q.forwardCall δ f τ u v U B = Q.codeCall δ f τ u v U B := by
  simp only [forwardCall,codeCall,Q.forwardTask_eq f τ _ h]

end PathPrinting.Forest.Search
