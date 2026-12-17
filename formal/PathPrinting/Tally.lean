module

public import PathPrinting.RevealRow
public import PathPrinting.TrimRecipe

@[expose] public section
noncomputable section
namespace PathPrinting

def hitsIn {n : ℕ} (x : Fin n → Bool) : ℕ := ∑ i, (x i).toNat

theorem hitsIn_cons {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    hitsIn (Fin.cons b x) = b.toNat + hitsIn x := by
  rw [hitsIn,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,hitsIn]

theorem meanOf_hits {n : ℕ} (x : Fin n → Bool) : meanOf x = (hitsIn x : ℝ) / n := by
  unfold meanOf Confidence.sampleMean hitsIn
  rw [← Fin.sum_univ_eq_sum_range,Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Confidence.bit,dite_eq_left i.isLt,Fin.eta]
  cases x i <;> simp

namespace Recipe

variable {P : Pricing} {A : Type} {p : PMF Bool} {w n : ℕ}

def bump {k : ℕ} (a : Fin (n+1)) (h : a.val+(k+1) ≤ n) (b : Bool) : Fin (n+1) :=
  ⟨a.val+b.toNat,by cases b <;> simp <;> omega⟩

theorem bump_room {k : ℕ} (a : Fin (n+1)) (h : a.val+(k+1) ≤ n) (b : Bool) :
    (bump a h b).val+k ≤ n := by
  cases b <;> simp [bump] <;> omega

/-- Tail recursion with just a remaining count and a running count.
Even an impossible bit value must give another fitting state. -/
def tally (ok : P Bool p w) (n : ℕ) (f : ℝ → Recipe P A) :
    (k : ℕ) → (a : Fin (n+1)) → a.val+k ≤ n → Recipe P A
  | 0, a, _ => f ((a.val:ℝ) / n)
  | k+1, a, h => .ask p w ok (fun b =>
      tally ok n f k (bump a h b) (bump_room a h b))

theorem tally_within (ok : P Bool p w) (f : ℝ → Recipe P A)
    {k m : ℕ} (a : Fin (n+1)) (h : a.val+k ≤ n)
    (hb : k*w ≤ m) (hf : ∀ x, (f x).Within (m-k*w)) :
    (tally ok n f k a h).Within m := by
  induction k generalizing m a with
  | zero => simpa [tally] using hf ((a.val:ℝ) / n)
  | succ k ih =>
    rw [tally,Within]
    rw [Nat.succ_mul] at hb hf
    refine ⟨by omega,fun b => ih _ _ (by omega) ?_⟩
    rw [show m - w - k*w = m - (k*w+w) by omega]
    exact hf

end Recipe
end PathPrinting
