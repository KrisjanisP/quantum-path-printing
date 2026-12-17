module

public import PathPrinting.PaidSwap
public import PathPrinting.UniformSplit

@[expose] public section
noncomputable section
namespace PathPrinting.SeedWalk

variable {A B : Type} (test : A → Paid Bool) (emit : A → Paid B) (fallback : B)

/-- Proof model: all seeds are fixed but the measurements are fresh. -/
def fixedTrials : (k : ℕ) → (Fin k → A) → Paid B
  | 0, _ => Paid.ret fallback
  | k+1, w => (test (w 0)).seq fun ok =>
      if ok then emit (w 0) else fixedTrials k (Fin.tail w)

variable [Fintype A] [Nonempty A]

/-- Execution draws one seed, reuses it on acceptance, and drops it
before drawing another one on rejection. No array of seeds or tests. -/
def freshTrials : ℕ → Paid B
  | 0 => Paid.ret fallback
  | k+1 => (uniformCall A).seq fun a =>
      (test a).seq fun ok => if ok then emit a else freshTrials k

/-- Delaying the draws preserves the entire joint output/charge law.
The test can itself perform adaptive, paid operations. -/
theorem fresh_eq_fixed (k : ℕ) :
    freshTrials test emit fallback k =
      (uniformCall (Fin k → A)).seq (fixedTrials test emit fallback k) := by
  induction k with
  | zero =>
    change Paid.ret fallback = (uniformCall (Fin 0 → A)).seq (fun _ => Paid.ret fallback)
    rw [uniform_const]
  | succ k ih =>
    rw [freshTrials,uniform_split]
    congr 1
    funext a
    simp only [fixedTrials,Fin.cons_zero,Fin.tail_cons]
    rw [Paid.seq_swap (uniformCall (Fin k → A)) (test a)]
    congr 1
    funext ok
    cases ok <;> simp only [Bool.false_eq_true,↓reduceIte,ih,uniform_const]

end PathPrinting.SeedWalk
