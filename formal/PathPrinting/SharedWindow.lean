module

public import PathPrinting.TrimRecipe

@[expose] public section
namespace PathPrinting.Recipe
variable {P : Pricing} {X A B : Type}

/-- Hand the end time of this computation to a continuation. This is a
specification on an already trimmed tree, not a second run of the clock. -/
def atExit (k : A → ℕ → Recipe P B) : Recipe P A → ℕ → Recipe P B
  | .stop a, t => k a t
  | .reserve w r, t => .reserve w (atExit k r (t+w))
  | .ask p w h f, t => .ask p w h (fun a => atExit k (f a) (t+w))

theorem atExit_stop (r : Recipe P A) (t : ℕ) :
    atExit (fun a _ => stop a) r t = r := by
  induction r generalizing t with
  | stop => rfl
  | reserve w r ih => simp only [atExit,ih]
  | ask p w h f ih => simp only [atExit,ih]

/-- If the parent deadline is strictly earlier, timeout propagates.
On a tie the child times out locally and zero-price parent work can
still finish. The continuation sees the updated absolute time. -/
def resume (m b : ℕ) (f : Option X → Recipe P A) (k : Option A → ℕ → Recipe P B)
    (endAt : ℕ) (z : Option X) (t : ℕ) : Recipe P B :=
  if z.isSome ∨ m ≤ b then atExit k ((f z).trim (endAt-t)) t else k none t

theorem trim_window (r : Recipe P X) (f : Option X → Recipe P A)
    (k : Option A → ℕ → Recipe P B) (t m b : ℕ) :
    atExit k (((r.trim m).follow f).trim b) t =
      atExit (resume m b f k (t+b)) (r.trim (min m b)) t := by
  induction r generalizing t m b with
  | stop x => simp [trim,follow,atExit,resume]
  | reserve w _ ih | ask _ w _ _ ih =>
    by_cases hw : w ≤ m
    · by_cases hb : w ≤ b
      · simp only [trim,follow,hw,hb,le_min_iff,and_self,↓reduceIte,atExit,ih,
          show min (m-w) (b-w) = min m b - w by omega]
        have hr : resume (m-w) (b-w) f k (t+w+(b-w)) = resume m b f k (t+b) := by
          funext z i
          simp only [resume,show t+w+(b-w) = t+b by omega,show m-w ≤ b-w ↔ m ≤ b by omega]
        rw [hr]
      · simp [trim,follow,hw,hb,atExit,resume,min_eq_right (by omega : b ≤ m),
          show ¬m ≤ b by omega]
    · by_cases h : m ≤ b
      · simp [trim,follow,hw,h,atExit,resume,show t+b-(t+m) = b-m by omega]
      · simp [trim,follow,hw,h,min_eq_right (by omega : b ≤ m),show ¬w ≤ b by omega,atExit,resume]

end PathPrinting.Recipe
