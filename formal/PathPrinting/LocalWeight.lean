module

public import PathPrinting.BranchLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Press
variable {I A H B C V : Type} [Fintype I] [Fintype B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (p : Press I A H B C V)

open Classical in
/-- At the horizon, count only stopped branches with the requested output. -/
def leaf (w : List V) (z : Option C × List V) (v : Bank I H) : ℝ :=
  if z = (none,w) then ‖v‖^2 else 0

variable (o : I → A) (w : List V) in
/-- Sum the terminal weights of all continuations from an unnormalized state. -/
def back : ℕ → (Option C × List V) → Bank I H → ℝ
  | 0 => leaf w
  | t+1 => fun z v =>
      ∑ b, back t (p.advance z b) (p.operator z.1 b (p.fetch o z.1 v))

theorem back_zero (o : I → A) (w : List V) (t : ℕ) (z : Option C × List V) :
    p.back o w t z 0 = 0 := by
  induction t generalizing z with
  | zero => simp [back,leaf]
  | succ t ih =>
    have hf : p.fetch o z.1 0 = 0 := by
      ext i
      simp [fetch]
    simp [back,hf,ih]

theorem back_stop (o : I → A) (w u : List V) (t : ℕ) (v : Bank I H) :
    p.back o w t (none,u) v = leaf (C := C) w (none,u) v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    classical
    obtain ⟨hf,ha,hp,hz⟩ := p.stopped o u v
    change (∑ b, p.back o w t (p.advance (none,u) b)
      (p.operator none b (p.fetch o none v))) = _
    rw [hf,Finset.sum_eq_single p.pad]
    · rw [ha,hp,ih]
    · intro b _ hb
      rw [hz b hb,p.back_zero]
    · simp

theorem sum_back (o : I → A) (w : List V) (t n : ℕ) :
    (∑ l : Log B n, p.back o w t (p.record l) (p.branch o n l)) =
      ∑ l : Log B (n+t), leaf w (p.record l) (p.branch o (n+t) l) := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    calc
      (∑ l : Log B n, p.back o w (t+1) (p.record l) (p.branch o n l)) =
          ∑ l : Log B (n+1), p.back o w t (p.record l) (p.branch o (n+1) l) :=
        (log_sum (fun (l : Log B n) b =>
          p.back o w t (p.advance (p.record l) b)
            (p.operator (p.record l).1 b (p.fetch o (p.record l).1 (p.branch o n l))))).symm
      _ = _ := by
        rw [show n+(t+1) = (n+1)+t from (Nat.succ_add_eq_add_succ n t).symm]
        exact ih (n+1)

theorem back_le (o : I → A) (w : List V) (t : ℕ) :
    ∑ b, p.back o w t (p.beginAt b) (p.prepare b) ≤ (p.stream t o w).toReal := by
  classical
  rw [← log_zero (fun b => p.back o w t (p.beginAt b) (p.prepare b))]
  change (∑ l : Log B 0, p.back o w t (p.record l) (p.branch o 0 l)) ≤ _
  rw [p.sum_back o w t 0,Nat.zero_add,p.stream_eq,p.output_prob]
  apply Finset.sum_le_sum
  intro l _
  by_cases h : p.record l = (none,w)
  · simp [leaf,h]
  · simp only [leaf,ite_eq_right h]
    split
    · exact sq_nonneg _
    · exact le_rfl

end PathPrinting.Deferred.Press
