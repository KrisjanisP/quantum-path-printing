module

public import PathPrinting.BallSamples

@[expose] public section
namespace PathPrinting.Electrical

def prefer {A : Type} : Option A → Option A → Option A
  | some a, _ => some a
  | none, b => b

def firstPass {A : Type} : (n : ℕ) → (Fin n → Option A) → Option A
  | 0, _ => none
  | n+1, d => prefer (d 0) (firstPass n (fun i => d i.succ))

def Answered {A : Type} (ok : A → Prop) (needed : Prop) : Option A → Prop
  | none => ¬ needed
  | some a => ok a

theorem Answered.prefer {A : Type} {ok : A → Prop}
    {u v : Option A} {P Q : Prop}
    (hu : Answered ok P u) (hv : Answered ok Q v) :
    Answered ok (P ∨ Q) (prefer u v) := by
  cases u with
  | some a => exact hu
  | none =>
    cases v with
    | some a => exact hv
    | none => exact fun h => h.elim hu hv

theorem firstPass_ok {A : Type} {n : ℕ} {ok : A → Prop}
    {need : Fin n → Prop} {d : Fin n → Option A}
    (h : ∀ i, Answered ok (need i) (d i)) :
    Answered ok (∃ i, need i) (firstPass n d) := by
  induction n with
  | zero =>
    exact fun ⟨i, _⟩ => Fin.elim0 i
  | succ n ih =>
    have hp := Answered.prefer (h 0) (ih (fun i => h i.succ))
    have he : (∃ i, need i) → need 0 ∨ ∃ i : Fin n, need i.succ := by
      rintro ⟨i, hi⟩
      cases i using Fin.cases with
      | zero => exact Or.inl hi
      | succ i => exact Or.inr ⟨i, hi⟩
    cases hd : firstPass (n+1) d with
    | none =>
      change Answered ok (need 0 ∨ ∃ i : Fin n, need i.succ)
        (firstPass (n+1) d) at hp
      rw [hd] at hp
      change ¬ (∃ i, need i)
      intro hn
      apply hp
      exact he hn
    | some a =>
      change Answered ok (need 0 ∨ ∃ i : Fin n, need i.succ)
        (firstPass (n+1) d) at hp
      rw [hd] at hp
      exact hp

theorem collect_pass {A : Type} {n : ℕ} {ok : A → Prop}
    (need : Fin n → Prop) (d : Fin n → Paid (Option A))
    {T δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i, Paid.Meets (d i) (Answered ok (need i)) T δ) :
    Paid.Meets ((Paid.collect n d).send (firstPass n))
      (Answered ok (∃ i, need i)) (n*T) (n*δ) := by
  apply (Paid.collect_meets hδ d (fun i => Answered ok (need i)) h).send
  intro v hv
  exact firstPass_ok hv

end PathPrinting.Electrical
