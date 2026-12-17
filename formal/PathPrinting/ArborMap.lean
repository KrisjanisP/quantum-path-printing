module

public import PathPrinting.ArborPlan
public import PathPrinting.SingleLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Dialogue
variable {Ω Ψ Φ A B : Type} {q : Menu Ω} {r : Menu Ψ} {u : Menu Φ}

/-- Relabel the questions and include answers in a possibly larger type.
We only have to simulate replies in the image. -/
structure Inclusion (q : Menu Ω) (r : Menu Ψ) where
  addr : q.Index → r.Index
  cast : ∀ i, q.Answer i → r.Answer (addr i)
  price : ∀ i, r.price (addr i) = q.price i

namespace Inclusion
variable (e : Inclusion q r)

/-- The postcondition may restrict the *shared* return value. For
example a successful split must be an edge of the smaller graph. -/
inductive Matches (P : A → Prop) : Dialogue q A → Dialogue r A → Prop where
  | stop {x : A} (h : P x) : Matches P (.stop x) (.stop x)
  | ask {i : q.Index} {k : q.Answer i → Dialogue q A}
      {l : r.Answer (e.addr i) → Dialogue r A}
      (h : ∀ x, Matches P (k x) (l (e.cast i x))) :
      Matches P (.ask i k) (.ask (e.addr i) l)

variable {e} {P : A → Prop} {S : B → Prop} {t : Dialogue q A} {v : Dialogue r A}

theorem Matches.bind {k : A → Dialogue q B} {l : A → Dialogue r B} (h : e.Matches P t v)
    (hl : ∀ x, P x → e.Matches S (k x) (l x)) :
    e.Matches S (t.bind k) (v.bind l) := by
  induction h with
  | stop h => exact hl _ h
  | ask _ ih => exact .ask ih

theorem Matches.chain {k : A → Dialogue q B} {l : A → Dialogue r B}
    (h : e.Matches (fun _ => True) t v) (hl : ∀ x, e.Matches S (k x) (l x)) :
    e.Matches S (t.bind k) (v.bind l) :=
  h.bind fun x _ => hl x

end Inclusion

/-- Expand a decision tree into smaller requests. Settle the
answer-dependent upper bound once, at the end of the actual branch. -/
def settle (charge : ℕ → Dialogue u Unit) (read : ∀ i, Dialogue u (r.Answer i))
    (price : A → ℕ) : Dialogue r A → ℕ → Dialogue u A
  | .stop a, s => (charge (price a - s)).post fun _ => a
  | .ask i l, s => (read i).bind fun y => settle charge read price (l y) (s + r.price i)

theorem Inclusion.Matches.settled {e : Inclusion q r} {P : A → Prop}
    {t : Dialogue q A} {v : Dialogue r A} (h : e.Matches P t v)
    (f : ∀ j, Paid (u.Answer j)) (charge : ℕ → Dialogue u Unit)
    (read : ∀ i, Dialogue u (r.Answer i)) {W : Pricing} (L : ∀ i, PMF (q.Answer i))
    (ok : ∀ i, W (q.Answer i) (L i) (q.price i))
    (hc : ∀ w, (charge w).serve f = PMF.pure ((),w))
    (hr : ∀ i, (read (e.addr i)).serve f = (ticket (L i) (q.price i)).send (e.cast i))
    (price : A → ℕ) (s : ℕ) :
    (v.settle charge read price s).serve f = (t.direct L ok price s).law := by
  induction h generalizing s with
  | stop h =>
    rw [settle,serve_post,hc,direct,Recipe.bill]
    simp only [Paid.send,PMF.pure_map]
  | ask _ ih =>
    rw [settle,serve_bind,hr,Paid.seq_send,direct,Recipe.law,e.price]
    exact congrArg (Paid.seq _) (funext fun x => ih x _)

end PathPrinting.Dialogue
