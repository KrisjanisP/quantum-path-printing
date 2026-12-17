module

public import PathPrinting.ArborPlan
public import PathPrinting.PulsePacket

@[expose] public section
noncomputable section
namespace PathPrinting.Dialogue

open Forest

variable {Ω : Type} {q : Menu Ω}

/-- Take the mean of `n` replies, keeping only the number of true replies.
The empty ballot returns zero. -/
def ballot (t : Dialogue q Bool) (n : ℕ) : Dialogue q ℝ :=
  go n 0 (by simp)
where
  go : (k : ℕ) → (a : Fin (n+1)) → a.val+k ≤ n → Dialogue q ℝ
    | 0, a, _ => .stop ((a.val:ℝ) / n)
    | k+1, a, h => t.bind fun b =>
        go k (Recipe.bump a h b) (Recipe.bump_room a h b)

theorem serve_ballot (f : ∀ i, Paid (q.Answer i)) (t : Dialogue q Bool) (n : ℕ)
    {p : ℝ} {hp : p ∈ Set.Icc (0:ℝ) 1} {w : ℕ}
    (ht : t.serve f = ticket (binaryPMF p hp) w) :
    (ballot t n).serve f = ticket (meanLaw p hp n) (n*w) := by
  let P : Pricing := fun _ _ _ => True
  have ok : P Bool (binaryPMF p hp) w := True.intro
  have coincide (k : ℕ) (a : Fin (n+1)) (h : a.val+k ≤ n) :
      (ballot.go t n k a h).serve f =
        (Recipe.tally ok n (fun z => .stop z) k a h).law := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih => simp only [ballot.go,serve_bind,ht,Recipe.tally,Recipe.law,ih]
  rw [ballot,coincide]
  erw [Recipe.measure_row (binary p hp) ok n (fun z => .stop z)]
  rw [show (fun z : ℝ => (Recipe.stop z : Recipe P ℝ).law) = Paid.ret by rfl,
    Paid.seq_ret]
  rfl

end PathPrinting.Dialogue
