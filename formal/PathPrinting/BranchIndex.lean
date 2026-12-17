module

public import PathPrinting.BranchRead

@[expose] public section
namespace PathPrinting.Deferred
variable {B : Type} {t T : ℕ}

/-- One preparation result, then one new result per query. Most recent
first; the control and chronological output are recovered by a fold. -/
abbrev Log (B : Type) (t : ℕ) := Fin (t+1) → B
abbrev Shelf (B : Type) (T : ℕ) := (t : Fin (T+1)) × Log B t.val

def older (l : Log B (t+1)) : Log B t := fun i => l i.succ

def store (h : t ≤ T) : Log B t ↪ Shelf B T where
  toFun l := ⟨⟨t,Nat.lt_succ_of_le h⟩,l⟩
  inj' := fun _ _ he => eq_of_heq (Sigma.mk.inj he).2

theorem log_zero [Fintype B] {A : Type} [AddCommMonoid A] (f : B → A) :
    (∑ l : Log B 0, f (l 0)) = ∑ b, f b := by
  let e : Log B 0 ≃ B :=
    ⟨fun l => l 0,fun b _ => b,fun l => by funext i; rw [show i = 0 by omega],fun _ => rfl⟩
  exact e.sum_comp f

theorem log_sum [Fintype B] {A : Type} [AddCommMonoid A] (f : Log B t → B → A) :
    (∑ l : Log B (t+1), f (older l) (l 0)) = ∑ l : Log B t, ∑ b : B, f l b := by
  let e := Fin.consEquiv (n := t+1) (fun _ => B)
  rw [← e.sum_comp (fun l => f (older l) (l 0)),Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro b _
  have ho : older (e (b,l)) = l := Fin.tail_cons (α := fun _ => B) b l
  rw [ho]
  rfl

end PathPrinting.Deferred
