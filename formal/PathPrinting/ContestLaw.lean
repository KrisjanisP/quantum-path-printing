module

public import PathPrinting.Paid

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

variable {A : Type}

def playNext (cmp : A → A → Paid A) : Option A → Option A → Paid (Option A)
  | none, b => Paid.ret b
  | a, none => Paid.ret a
  | some a, some b => (cmp a b).send some

def playRow (cmp : A → A → Paid A) : (n : ℕ) → (Fin n → Option A) → Option A → Paid (Option A)
  | 0, _, s => Paid.ret s
  | n+1, d, s => (playNext cmp s (d 0)).seq (playRow cmp n (fun i => d i.succ))

def Allowed (ok : A → Prop) (s : Option A) := ∀ a, s = some a → ok a
def Holds (good : A → Prop) (s : Option A) := ∃ a, s = some a ∧ good a

private theorem playNext_meets {cmp : A → A → Paid A} {ok good : A → Prop} {T δ : ℝ}
    (ht : 0 ≤ T) (hδ : 0 ≤ δ)
    (hc : ∀ a b, ok a → ok b → Paid.Meets (cmp a b)
      (fun u => ok u ∧ (good a ∨ good b → good u)) T δ)
    (s t : Option A) (hs : Allowed ok s) (hast : Allowed ok t) :
    Paid.Meets (playNext cmp s t)
      (fun u => Allowed ok u ∧ (Holds good s ∨ Holds good t → Holds good u)) T δ := by
  cases s with
  | none =>
    apply Paid.ret_meets _ ht hδ
    exact ⟨hast, by simp [Holds]⟩
  | some a =>
    cases t with
    | none =>
      apply Paid.ret_meets _ ht hδ
      exact ⟨hs, by simp [Holds]⟩
    | some b =>
      apply (hc a b (hs a rfl) (hast b rfl)).send
      intro u hu
      simpa [Allowed, Holds] using hu

theorem playRow_meets {cmp : A → A → Paid A} {ok good : A → Prop} {T δ : ℝ}
    (ht : 0 ≤ T) (hδ : 0 ≤ δ)
    (hc : ∀ a b, ok a → ok b → Paid.Meets (cmp a b)
      (fun u => ok u ∧ (good a ∨ good b → good u)) T δ)
    {n : ℕ} (d : Fin n → Option A) (hd : ∀ i, Allowed ok (d i))
    (s : Option A) (hs : Allowed ok s) :
    Paid.Meets (playRow cmp n d s)
      (fun u => Allowed ok u ∧ (Holds good s ∨ (∃ i, Holds good (d i)) → Holds good u))
      (n*T) (n*δ) := by
  induction n generalizing s with
  | zero =>
    apply Paid.ret_meets _ (by simp) (by simp)
    exact ⟨hs, by simp⟩
  | succ n ih =>
    rw [playRow, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul,
      add_comm _ T, add_comm _ δ]
    apply (playNext_meets ht hδ hc s (d 0) hs (hd 0)).seq (by positivity)
    intro u hu
    apply (ih (fun i => d i.succ) (fun i => hd i.succ) u hu.1).weaken
    · intro v hv
      refine ⟨hv.1, ?_⟩
      intro h
      apply hv.2
      rcases h with h | ⟨i, hi⟩
      · exact Or.inl (hu.2 (Or.inl h))
      · cases i using Fin.cases with
        | zero => exact Or.inl (hu.2 (Or.inr hi))
        | succ i => exact Or.inr ⟨i, hi⟩
    · rfl
    · rfl

end PathPrinting.Electrical
