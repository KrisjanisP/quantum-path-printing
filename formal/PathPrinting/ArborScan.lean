module

public import PathPrinting.ArborPlan
public import PathPrinting.PaidPrepare

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor

variable {Ω : Type} {q : Menu Ω}

def count {V : Type} (ask : V → V → Dialogue q (Option (V × V))) (y : V) :
    ℕ → V → Dialogue q (ℕ × ℕ)
  | 0, _ => .stop (0,0)
  | n+1, x => (ask x y).bind fun a =>
      match a with
      | none => .stop (0,1)
      | some (_,v) => (count ask y n v).post (fun a => (a.1+1,a.2+1))

def overloaded {I : Type} [DecidableEq I] (ask : I → Dialogue q (ℕ × ℕ))
    (b : ℕ) : List I → Dialogue q (Finset I × ℕ)
  | [] => .stop (∅, 0)
  | j :: l => (ask j).bind fun answer =>
      (overloaded ask b l).post fun result =>
        (if b < answer.1 then insert j result.1 else result.1, answer.2 + result.2)

theorem serve_count {V : Type} (f : ∀ i, Paid (q.Answer i))
    (ask : V → V → Dialogue q (Option (V × V))) (y : V) (n : ℕ) (x : V) :
    (count ask y n x).serve f = countCall (fun a b => (ask a b).serve f) y n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      simp only [count, countCall, Dialogue.serve_bind]
      congr 1
      funext a
      cases a with
      | none => rfl
      | some e =>
          rcases e with ⟨u,v⟩
          simp only [Dialogue.serve_post, ih]

theorem serve_overloaded {I : Type} [DecidableEq I]
    (f : ∀ i, Paid (q.Answer i)) (ask : I → Dialogue q (ℕ × ℕ))
    (b : ℕ) (l : List I) :
    (overloaded ask b l).serve f = overloadedCall (fun j => (ask j).serve f) b l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
      simp only [overloaded, overloadedCall, Dialogue.serve_bind, Dialogue.serve_post, ih]

def prepare {V : Type} {G : SimpleGraph V} (Q : CutPlan G)
    (x y : V) (i : ℕ) (A : Q.Stamps)
    (single : Fin Q.L → V → V → Dialogue q (Option (V × V)))
    (joint : Finset (Fin Q.L) → V → V → Dialogue q (Option (V × V))) :
    Dialogue q (Q.Stamps × ℕ) :=
  (overloaded (fun j => count (single j) y (Q.N^16+1) x)
    (Q.N^16) (List.finRange Q.L)).bind fun result =>
      let D := Q.marked A i ∪ result.1
      (count (joint D) y (Q.L*Q.N^16) x).post
        (fun z => (Q.mark A i D, 1+z.1))

theorem serve_prepare {V : Type} {G : SimpleGraph V}
    (f : ∀ i, Paid (q.Answer i)) (Q : CutPlan G)
    (x y : V) (i : ℕ) (A : Q.Stamps)
    (single : Fin Q.L → V → V → Dialogue q (Option (V × V)))
    (joint : Finset (Fin Q.L) → V → V → Dialogue q (Option (V × V))) :
    (prepare Q x y i A single joint).serve f =
      Q.prepCall x y i A (fun j a b => (single j a b).serve f)
        (fun j a b => (joint j a b).serve f) := by
  simp only [prepare, CutPlan.prepCall, Dialogue.serve_bind, Dialogue.serve_post,
    serve_overloaded, serve_count]

end PathPrinting.Forest.Arbor
