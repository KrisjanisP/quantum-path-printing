module

public import PathPrinting.Observations
public import PathPrinting.ReversibleOrder
public import PathPrinting.TapeDigits

@[expose] public section
namespace PathPrinting.SeedWalk.Stream

variable {S D : Type} (move : D → Equiv.Perm S)

/-- Scatter observations into a finite Boolean stream while advancing the state. -/
def scatter : {L : ℕ} → (Fin L → D) → (Fin L → S → Bool) →
    S → (Fin L → Bool) → S × (Fin L → Bool)
  | 0, _, _, x, flags => (x, flags)
  | _+1, w, test, x, flags =>
    let tail := scatter (Fin.tail w) (Fin.tail test) (move (w 0) x) (Fin.tail flags)
    (tail.1, Fin.cons (flags 0 ^^ test 0 x) tail.2)

/-- Reverse the tail first, then reverse the first move and observation. -/
def unscatter : {L : ℕ} → (Fin L → D) → (Fin L → S → Bool) →
    S → (Fin L → Bool) → S × (Fin L → Bool)
  | 0, _, _, x, flags => (x, flags)
  | _+1, w, test, x, flags =>
    let tail := unscatter (Fin.tail w) (Fin.tail test) x (Fin.tail flags)
    let prev := (move (w 0)).symm tail.1
    (prev, Fin.cons (flags 0 ^^ test 0 prev) tail.2)

theorem unscatter_scatter {L : ℕ} (w : Fin L → D) (test : Fin L → S → Bool)
    (x : S) (flags : Fin L → Bool) :
    unscatter move w test (scatter move w test x flags).1
      (scatter move w test x flags).2 = (x, flags) := by
  induction L generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [scatter, unscatter, Fin.tail_cons, Fin.cons_zero]
    rw [ih]
    simp

theorem scatter_false_apply {L : ℕ} (w : Fin L → D) (test : Fin L → S → Bool)
    (x : S) (i : Fin L) :
    (scatter move w test x (fun _ => false)).2 i = test i (visit move x w i) := by
  induction L generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [scatter, visit]
    · simpa [scatter, visit, Fin.tail_def] using
        ih (Fin.tail w) (Fin.tail test) (move (w 0) x) j

/-- Compute the OR of the observations, then restore the stream and state. -/
def collect {L : ℕ} (w : Fin L → D) (test : Fin L → S → Bool)
    (x : S) (b : Bool) : (S × (Fin L → Bool)) × Bool :=
  let scattered := scatter move w test x (fun _ => false)
  let j := Hash.numeral L ((boolWord L).symm scattered.2)
  let result := (Ripple.program L Ripple.nonzero).run (Ripple.blank j b)
  (unscatter move w test scattered.1 scattered.2, result.2.2)

private theorem packed_zero (L : ℕ) :
    (boolWord L) ((Hash.numeral L).symm 0) = (fun _ => false) := by
  funext i
  simp [boolWord, Hash.numeral_symm_apply, bitBool, Hash.residue, finTwoEquiv]

private theorem packed_ne_zero {L : ℕ} (flags : Fin L → Bool) :
    Hash.numeral L ((boolWord L).symm flags) ≠ 0 ↔
      ∃ i, flags i = true := by
  have hz : Hash.numeral L ((boolWord L).symm flags) = 0 ↔
      flags = (fun _ => false) := by
    constructor
    · intro h
      have h' := congrArg (fun j => (boolWord L) ((Hash.numeral L).symm j)) h
      simpa [packed_zero] using h'
    · intro h
      rw [h, ← packed_zero]
      simp
  rw [← not_iff_not]
  simp only [not_not]
  rw [hz]
  simp only [not_exists, Bool.not_eq_true]
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    funext i
    exact h i

theorem collect_eq {L : ℕ} (w : Fin L → D) (test : Fin L → S → Bool)
    (x : S) (b : Bool) :
    collect move w test x b =
      ((x, fun _ => false),
        b ^^ (List.finRange L).any (fun i => test i (visit move x w i))) := by
  unfold collect
  dsimp only
  rw [Ripple.nonzero_run, unscatter_scatter]
  simp only [Ripple.blank]
  congr 1
  cases b <;> simp only [Bool.false_xor, Bool.true_xor]
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp [packed_ne_zero, scatter_false_apply]

end PathPrinting.SeedWalk.Stream
