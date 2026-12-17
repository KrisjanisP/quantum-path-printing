module

public import PathPrinting.Fiber

@[expose] public section

namespace PathPrinting.Recovery

variable {I : Type}

def Inherits (par p : I → Option I) (coded : I → Bool) : Prop :=
  ∀ i, p i = (par i).bind (fun u => if coded u then some u else p u)

theorem Inherits.ancestor {par p : I → Option I} {coded : I → Bool}
    (h : Inherits par p coded) (level : I → ℕ)
    (lt : ∀ i u, par i = some u → level u < level i)
    (R : I → I → Prop) (step : ∀ i u, par i = some u → R i u)
    (trans : ∀ i j k, R i j → R j k → R i k)
    (i v : I) (hi : p i = some v) : R i v ∧ coded v = true := by
  induction hn : level i using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    cases hp : par i with
    | none =>
      have := h i
      simp [hp, hi] at this
    | some u =>
      cases hc : coded u with
      | false =>
        have huv : p u = some v := by
          simpa [hp, hc] using (h i).symm.trans hi
        have hu := ih (level u) (by simpa [hn] using lt i u hp) u huv rfl
        exact ⟨trans i u v (step i u hp) hu.1, hu.2⟩
      | true =>
        have huv : u = v := by
          simpa [hp, hc] using (h i).symm.trans hi
        subst v
        exact ⟨step i u hp, hc⟩

theorem Inherits.cover [Fintype I] [DecidableEq I]
    {par p : I → Option I} {coded : I → Bool}
    (h : Inherits par p coded) (i v : I) (hi : p i = some v) :
    par i = some v ∨ ∃ u ∈ skipped p (fun i => coded i = true) v, par i = some u := by
  cases hp : par i with
  | none =>
    have := h i
    simp [hp, hi] at this
  | some u =>
    cases hc : coded u with
    | false =>
      have huv : p u = some v := by
        simpa [hp, hc] using (h i).symm.trans hi
      right
      exact ⟨u, by simp [skipped, huv, hc], rfl⟩
    | true =>
      have huv : u = v := by
        simpa [hp, hc] using (h i).symm.trans hi
      subst v
      exact Or.inl rfl

end PathPrinting.Recovery
