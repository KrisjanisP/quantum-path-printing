module

public import PathPrinting.SortCycle

@[expose] public section
namespace PathPrinting.Electrical.Board.Slide
variable {E : Type} {n : ℕ} (ω : ℕ → Option E) (cmp : ℕ → ℕ → Bool)

theorem done_iff (s : Cursor n) :
    remainingTicks s = 0 ↔ s = (0,s.2.1,none) := by
  rcases s with ⟨k,r,_|⟨x,j,hold,c⟩⟩
  · simp only [remainingTicks,Nat.add_zero,Prod.mk.injEq,eq_self,and_true]
    rw [Nat.mul_eq_zero,or_iff_left (by omega),Fin.ext_iff,Fin.val_zero]
  · simp [remainingTicks]

theorem tick_le (s : Cursor n) :
    remainingTicks (tick ω cmp s) ≤ remainingTicks s - 1 := by
  by_cases h : remainingTicks s = 0
  · have hh : tick ω cmp s = s := by rw [(done_iff s).mp h]; rfl
    rw [hh,h]
  · have := tick_lt ω cmp s (Nat.pos_of_ne_zero h)
    omega

theorem repeat_spec (s : Cursor n) (k : ℕ) :
    let t := Nat.repeat (tick ω cmp) k s
    value ω cmp t = value ω cmp s ∧ remainingTicks t ≤ remainingTicks s - k := by
  induction k with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Nat.repeat.eq_2,tick_value]
    exact ⟨ih.1,(tick_le ω cmp _).trans ((Nat.sub_le_sub_right ih.2 1).trans
      (Nat.sub_sub _ _ _).le)⟩

/-- Fixed length, padding with idle ticks after the last live row.
Each step touches at most one input or one buffer cell. -/
def clocked (ω : ℕ → Option E) (n : ℕ) (cmp : ℕ → ℕ → Bool) : Register n :=
  (Nat.repeat (tick ω cmp) (steps n) (start n)).2.1

theorem finish (s : Cursor n) (k : ℕ) (h : remainingTicks s ≤ k) :
    Nat.repeat (tick ω cmp) k s = (0,value ω cmp s,none) := by
  obtain ⟨hv,hl⟩ := repeat_spec ω cmp s k
  have he := (done_iff _).mp (Nat.eq_zero_of_le_zero (hl.trans (Nat.sub_eq_zero_of_le h).le))
  rw [← hv,he]
  rfl

theorem clocked_eq (ω : ℕ → Option E) (n : ℕ) (cmp : ℕ → ℕ → Bool) :
    clocked ω n cmp = run ω n cmp := by
  rw [clocked,finish ω cmp (start n) (steps n) le_rfl]
  rfl

theorem clocked_spec (ω : ℕ → Option E) (n : ℕ) (cmp : ℕ → ℕ → Bool) :
    Holds cmp (clocked ω n cmp) (indices ω n) := by
  rw [clocked_eq]
  exact run_spec ω n cmp

end PathPrinting.Electrical.Board.Slide
