module

public import PathPrinting.ArborPlan
public import PathPrinting.BillScan

@[expose] public section
noncomputable section
namespace PathPrinting.Dialogue

variable {Ω Ω' A : Type} {q : Menu Ω} {r : Menu Ω'}

def expand (charge : ℕ → Dialogue r Unit) (read : ∀ i, Dialogue r (q.Answer i))
    (slack : ∀ i, q.Answer i → ℕ) : Dialogue q A → Dialogue r A
  | .stop a => .stop a
  | .ask i k => (read i).bind fun x =>
      (charge (slack i x)).bind fun _ => expand charge read slack (k x)

theorem serve_expand (f : ∀ j, Paid (r.Answer j)) (charge : ℕ → Dialogue r Unit)
    (read : ∀ i, Dialogue r (q.Answer i)) (slack : ∀ i, q.Answer i → ℕ)
    {P : Pricing} (L : ∀ i, PMF (q.Answer i))
    (ok : ∀ i, P (q.Answer i) (L i) (q.price i))
    (hc : ∀ w, (charge w).serve f = PMF.pure ((),w))
    (hr : ∀ i, (read i).serve f = ticket (L i) (q.price i)) (t : Dialogue q A) :
    (t.expand charge read slack).serve f = (t.paying L ok slack).law := by
  induction t with
  | stop a => rfl
  | ask i k ih => simp only [expand, serve_bind, hr, hc, ih, paying, Recipe.law]

def replaceCalls (read : ∀ i, Dialogue r (q.Answer i)) : Dialogue q A → Dialogue r A
  | .stop a => .stop a
  | .ask i k => (read i).bind fun x => replaceCalls read (k x)

theorem serve_replaceCalls (f : ∀ j, Paid (r.Answer j))
    (read : ∀ i, Dialogue r (q.Answer i)) (g : ∀ i, Paid (q.Answer i))
    (h : ∀ i, (read i).serve f = g i) (t : Dialogue q A) :
    (t.replaceCalls read).serve f = t.serve g := by
  induction t with
  | stop a => rfl
  | ask i k ih => simp only [replaceCalls, serve_bind, h, ih, serve]

end PathPrinting.Dialogue
