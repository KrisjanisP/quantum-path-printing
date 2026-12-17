module

public import PathPrinting.ScribeBranch

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe

def veto {V R : Type} (bad : R → Bool) (q : Scribe V R) : Scribe V R :=
  fun x => if bad x then Paid.ret (.inl false) else q x

def vetoPhase {I : Type} {S : I → Type} (bad : I → Bool) : Phases S → Bool
  | none => false
  | some ⟨i,_⟩ => bad i

theorem veto_branch {V I : Type} {S : I → Type} (bad : I → Bool)
    (first : Paid I) (program : ∀ i, Scribe V (S i)) (start : ∀ i, S i) (k : ℕ) :
    (veto (vetoPhase bad) (branch first program start)).run (k+1) none =
      first.seq (fun i => if bad i then Paid.ret (false,[]) else (program i).run k (start i)) := by
  rw [run_succ]
  simp only [veto, vetoPhase, Bool.false_eq_true, ↓reduceIte, branch, Paid.seq_send]
  congr 1
  funext i
  rw [respond_none]
  cases h : bad i with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact lift_run (step := program i) (step' := veto (vetoPhase bad) (branch first program start))
      (fun y => some ⟨i,y⟩) (fun _ => by simp [veto, vetoPhase, h, branch]) k (start i)
  | true =>
    simp only [↓reduceIte]
    cases k with
    | zero => rfl
    | succ k =>
      simp [run_succ, veto, vetoPhase, h, Paid.ret, Paid.seq, respond]
      exact PMF.map_id _

end PathPrinting.Scribe
