module

public import PathPrinting.ArborPort

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
variable {V A : Type} [Fintype V] {a : ℕ} {b : Setup V} {c : V → ℕ}

/-- Test each individual reading against the unspent allowance before
issuing it. On rejection book only the residual balance and stop. -/
def trim : Micro b c a A → ℕ → Micro b c a (Option A)
  | .stop x, _ => .stop (some x)
  | .ask i k, m => if debit i ≤ m then
      .ask i fun y => trim (k y) (m-debit i)
    else .ask (.reserve m) (fun _ => .stop none)

/-- Universal in all replies, not just those of positive probability. -/
def Fits : Micro b c a A → ℕ → Prop
  | .stop _, _ => True
  | .ask i k, m => debit i ≤ m ∧ ∀ x, Fits (k x) (m-debit i)

theorem trim_fits (t : Micro b c a A) (m : ℕ) : Fits (trim t m) m := by
  induction t generalizing m with
  | stop => trivial
  | ask i k ih =>
    rw [trim]
    split
    · rw [Fits]
      exact ⟨by assumption,fun y => ih y _⟩
    · rw [Fits]
      exact ⟨le_refl _,fun _ => trivial⟩

theorem trim_eq (G : SimpleGraph V) (t : Micro b c a A) (m : ℕ) :
    (trim t m).serve (pay G) = (t.serve (pay G)).timeout m := by
  induction t generalizing m with
  | stop x => simp [trim,Dialogue.serve,Paid.timeout,Paid.ret,PMF.pure_map]
  | ask i k ih =>
    rw [trim,Dialogue.serve,pay,Recipe.ticket_timeout]
    split
    · simp only [Dialogue.serve,ih,pay]
    · simp [Dialogue.serve,pay,observe,debit,ticket,Paid.seq,Paid.ret,PMF.pure_map]

end PathPrinting.Forest.Arbor
