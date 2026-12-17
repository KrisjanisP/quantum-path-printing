module

public import PathPrinting.TestIndex

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Panel

/-- The two columns at (t,x,i) are the address component after t
complete rounds and its image under the reply at address i. -/
abbrev Place (I X : Type) (T : ℕ) := Bool × Fin (T+1) × X × I
abbrev Room (I X Y : Type) (T : ℕ) := Bank Y (EuclideanSpace ℂ (Place I X T))

variable {I X E A : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : ℕ}

/-- Closed constraints on the finite trajectory. Equal-answer Gram
identities are joint across *all* times and addresses. This permits
reconstructing one oracle rather than fresh actions for each query. -/
structure Valid (o : X → I → A) (v : Place I X T → E) : Prop where
  start : ∀ x y i, v (false,0,x,i) = v (false,0,y,i)
  mass : ∀ b t x, ∑ i, ‖v (b,t,x,i)‖^2 = 1
  answer : ∀ t u x y i j, o x i = o y j →
    inner ℂ (v (false,t,x,i)) (v (false,u,y,j)) = inner ℂ (v (true,t,x,i)) (v (true,u,y,j))
  next : ∀ (t : Fin T) x y,
    ∑ i, inner ℂ (v (true,t.castSucc,x,i)) (v (true,t.castSucc,y,i)) =
    ∑ i, inner ℂ (v (false,t.succ,x,i)) (v (false,t.succ,y,i))

variable {o : X → I → A} {v : Place I X T → E}

theorem Valid.small (h : Valid o v) (z : Place I X T) : ‖v z‖ ≤ 1 := by
  rcases z with ⟨b,t,x,i⟩
  have hsq : ‖v (b,t,x,i)‖^2 ≤ 1 :=
    (Finset.single_le_sum (f := fun j => ‖v (b,t,x,j)‖^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq (h.mass b t x)
  nlinarith

theorem Valid.transport {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (h : Valid o v) {w : Place I X T → F}
    (hi : ∀ z z', inner ℂ (w z) (w z') = inner ℂ (v z) (v z'))
    (he : ∀ z z', v z = v z' → w z = w z') : Valid o w where
  start x y i := he _ _ (h.start x y i)
  mass b t x := by
    rw [← h.mass b t x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),hi]
  answer t u x y i j ha := by rw [hi,hi,h.answer t u x y i j ha]
  next t x y := by simp only [hi]; exact h.next t x y

variable {Y R : Type} [Fintype Y] [Fintype X]

def score [DecidableEq R] (out : Y → R) (v : Place I X T → Room I X Y T) (x : X) (r : R) : ℝ :=
  ∑ y, if out y = r then ∑ i, ‖v (false,Fin.last T,x,i) y‖^2 else 0

end PathPrinting.Deferred.Panel
