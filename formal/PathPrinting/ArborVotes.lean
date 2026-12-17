module

public import PathPrinting.ArborBatch
public import PathPrinting.ArborMap
public import PathPrinting.ArborPadding
public import PathPrinting.ArborThresholds

@[expose] public section
namespace PathPrinting.Dialogue
variable {Ω Ψ A B : Type} {q : Menu Ω} {r : Menu Ψ}

/-- The labels of the counting tree are bounded integers, even for an
empty ballot. The real normalization is used only in the comparison proof. -/
def votes (t : Dialogue q Bool) (n : ℕ) : Dialogue q (Fin (n+1)) :=
  go n 0 (by simp)
where
  go : (k : ℕ) → (a : Fin (n+1)) → a.val+k ≤ n → Dialogue q (Fin (n+1))
    | 0, a, _ => .stop a
    | k+1, a, h => t.bind fun b =>
        go k (Recipe.bump a h b) (Recipe.bump_room a h b)

theorem bind_post (t : Dialogue q A) (f : A → B) {C : Type} (k : B → Dialogue q C) :
    (t.post f).bind k = t.bind (fun x => k (f x)) := by
  induction t with
  | stop => rfl
  | ask i next ih =>
    change Dialogue.ask i (fun x => ((next x).post f).bind k) = _
    exact congrArg (Dialogue.ask i) (funext ih)

theorem post_bind (t : Dialogue q A) (f : A → Dialogue q B) {C : Type} (p : B → C) :
    (t.bind f).post p = t.bind (fun x => (f x).post p) := by
  induction t with
  | stop => rfl
  | ask i m hm => exact congrArg (Dialogue.ask i) (funext hm)

theorem votes_eq (t : Dialogue q Bool) (n : ℕ) :
    (t.votes n).post (fun h => (h.val:ℝ)/n) = t.ballot n := by
  have go (k : ℕ) (j : Fin (n+1)) (h : j.val+k ≤ n) :
      (votes.go t n k j h).post (fun a => (a.val:ℝ)/n) = ballot.go t n k j h := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [votes.go,ballot.go,post_bind]
      exact congrArg (Dialogue.bind t) (funext fun _ => ih _ _)
  exact go _ _ _

noncomputable section

/-- Change just the reply alphabet. Physical addresses and prices are
preserved definitionally. `cast` interprets a finite reply for a proof. -/
structure Decoder (q : Menu Ω) where
  Code : q.Index → Type
  cast : ∀ i, Code i → q.Answer i

namespace Decoder
variable (e : Decoder q)

abbrev menu : Menu Empty := ⟨q.Index,e.Code,fun _ x => Empty.elim x,q.price⟩

def project : Dialogue q A → Dialogue e.menu A
  | .stop a => .stop a
  | .ask i k => .ask i (fun x => project (k (e.cast i x)))

theorem project_bind (t : Dialogue q A) (k : A → Dialogue q B) :
    e.project (t.bind k) = (e.project t).bind (fun x => e.project (k x)) := by
  induction t with
  | stop => rfl
  | ask i m ih =>
    exact congrArg (Dialogue.ask (q := e.menu) i) (funext fun x => ih (e.cast i x))

variable (charge : ℕ → Dialogue r Unit) (read : ∀ i, Dialogue r (e.Code i))
  (old : ∀ i, Dialogue r (q.Answer i)) (hr : ∀ i, (read i).post (e.cast i) = old i)

include hr in
theorem project_expand (slack : ∀ i, e.Code i → ℕ) (prior : ∀ i, q.Answer i → ℕ)
    (hs : ∀ i x, slack i x = prior i (e.cast i x)) (t : Dialogue q A) :
    (e.project t).expand charge read slack = t.expand charge old prior := by
  induction t with
  | stop => rfl
  | ask i k ih =>
    rw [project,expand,expand,← hr i,bind_post]
    exact congrArg (Dialogue.bind (read i)) (funext fun x => by rw [hs]; simp only [ih])

include hr in
theorem project_settle (price : A → ℕ) (t : Dialogue q A) (s : ℕ) :
    (e.project t).settle charge read price s = t.settle charge old price s := by
  induction t generalizing s with
  | stop => rfl
  | ask i k ih =>
    rw [project,settle,settle,← hr i,bind_post]
    exact congrArg (Dialogue.bind (read i)) (funext fun x => ih (e.cast i x) _)

end Decoder
end
end PathPrinting.Dialogue
