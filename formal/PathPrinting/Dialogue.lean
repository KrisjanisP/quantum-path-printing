module

public import PathPrinting.TimedTree

@[expose] public section
noncomputable section
namespace PathPrinting

inductive Dialogue {Ω : Type} (q : Menu Ω) (A : Type) where
  | stop (a : A)
  | ask (i : q.Index) (next : q.Answer i → Dialogue q A)

def Dialogue.eval {Ω A : Type} {q : Menu Ω} : Dialogue q A → Ω → A
  | .stop a, _ => a
  | .ask i next, w => (next (q.read i w)).eval w

def Dialogue.work {Ω A : Type} {q : Menu Ω} : Dialogue q A → Ω → ℕ
  | .stop _, _ => 0
  | .ask i next, w => q.price i + (next (q.read i w)).work w

def Dialogue.bind {Ω A B : Type} {q : Menu Ω} :
    Dialogue q A → (A → Dialogue q B) → Dialogue q B
  | .stop a, k => k a
  | .ask i next, k => .ask i (fun a => (next a).bind k)

theorem Dialogue.eval_bind {Ω A B : Type} {q : Menu Ω}
    (t : Dialogue q A) (k : A → Dialogue q B) (w : Ω) :
    (t.bind k).eval w = (k (t.eval w)).eval w := by
  induction t with
  | stop a => rfl
  | ask i next ih => exact ih (q.read i w)

theorem Dialogue.work_bind {Ω A B : Type} {q : Menu Ω}
    (t : Dialogue q A) (k : A → Dialogue q B) (w : Ω) :
    (t.bind k).work w = t.work w + (k (t.eval w)).work w := by
  induction t with
  | stop a => simp [bind, work, eval]
  | ask i next ih => simp [bind, work, eval, ih, Nat.add_assoc]

theorem Tree.dialogue {Ω A : Type} {q : Menu Ω} {f : Ω → A} {c : Ω → ℕ}
    (h : Tree q f c) : ∃ t : Dialogue q A, t.eval = f ∧ ∀ w, t.work w ≤ c w := by
  induction h with
  | pure a =>
      exact ⟨.stop a, rfl, fun _ => le_refl _⟩
  | ask i =>
      exact ⟨.ask i Dialogue.stop, rfl, fun _ => le_refl _⟩
  | @bind A B f c g d h hg ih ihg =>
      obtain ⟨t, ht, hcost⟩ := ih
      choose k hk hkc using ihg
      refine ⟨t.bind k, ?_, ?_⟩
      · funext w
        simp only [Dialogue.eval_bind, ht, hk]
      · intro w
        rw [Dialogue.work_bind, ht]
        exact Nat.add_le_add (hcost w) (hkc (f w) w)
  | @weaken A f c d h hle ih =>
      obtain ⟨t, ht, hcost⟩ := ih
      exact ⟨t, ht, fun w => le_trans (hcost w) (hle w)⟩

end PathPrinting
