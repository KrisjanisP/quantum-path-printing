module

public import PathPrinting.ArborTimeout

@[expose] public section
noncomputable section
namespace PathPrinting.Dialogue
variable {Ω Ψ A B : Type} {q : Menu Ω} {r : Menu Ψ}
  {P : q.Index → Prop} {S : r.Index → Prop}

/-- Every request in the syntax, even beyond an impossible reply. -/
def Uses (P : q.Index → Prop) : Dialogue q A → Prop
  | .stop _ => True
  | .ask i k => P i ∧ ∀ x, Uses P (k x)

theorem Uses.request {i : q.Index} (hi : P i) : (request q i).Uses P :=
  ⟨hi,fun _ => trivial⟩

theorem Uses.bind {t : Dialogue q A} {k : A → Dialogue q B} (ht : t.Uses P)
    (hk : ∀ x, (k x).Uses P) : (t.bind k).Uses P := by
  induction t with
  | stop => exact hk _
  | ask i k ih => exact ⟨ht.1,fun x => ih x (ht.2 x)⟩

theorem Uses.post {t : Dialogue q A} (ht : t.Uses P) (k : A → B) :
    (t.post k).Uses P := ht.bind fun _ => trivial

theorem Uses.replace {t : Dialogue q A} (ht : t.Uses P)
    (read : ∀ i, Dialogue r (q.Answer i)) (hr : ∀ i, P i → (read i).Uses S) :
    (t.replaceCalls read).Uses S := by
  induction t with
  | stop => trivial
  | ask i k ih => exact (hr i ht.1).bind fun x => ih x (ht.2 x)

theorem Uses.serve_eq {t : Dialogue q A} (ht : t.Uses P)
    (f g : ∀ i, Paid (q.Answer i)) (h : ∀ i, P i → f i = g i) :
    t.serve f = t.serve g := by
  induction t with
  | stop => rfl
  | ask i k ih =>
    rw [serve,serve,h i ht.1]
    exact congrArg (Paid.seq _) (funext fun x => ih x (ht.2 x))

end PathPrinting.Dialogue

namespace PathPrinting.Forest.Arbor
variable {V : Type} [Fintype V] {a : ℕ} {b : Setup V} {c : V → ℕ}

def SizeOK (V : Type) [Fintype V] (T : ℕ) :=
  T ≤ 8*Fintype.card V ∧ ∃ q : ℕ, T = 2^q

def callOK : Call V a → Prop
  | .scale | .draw => True
  | .root T _ => SizeOK V T
  | .edge u .. | .estimate u | .read u .. | .tag u .. => SizeOK V u.T

def opOK : Op b c a → Prop
  | .reserve _ | .draw | .scale .. => True
  | .root T .. => SizeOK V T
  | .pin u .. | .pair u .. | .flag u .. => SizeOK V u.T

end PathPrinting.Forest.Arbor
