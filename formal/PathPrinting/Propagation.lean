module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PathPrinting.GraphFlow

/-- A convex sequence with nonpositive values at the good points of an interval
cannot have a positive value. -/
lemma discrete_maximum (a b : ℕ) (good : ℕ → Prop) (f : ℕ → ℝ)
    (hab : a ≤ b) (ha : good a) (hb : good b)
    (hgood : ∀ i, a ≤ i → i ≤ b → good i → f i ≤ 0)
    (hconv : ∀ i, a < i → i < b → ¬good i → 2*f i ≤ f (i-1)+f (i+1)) :
    ∀ i, a ≤ i → i ≤ b → f i ≤ 0 := by
  have hforward : ∀ k, ∀ i, b-i = k → a < i → i ≤ b →
      0 < f i → f (i-1) < f i → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hk hai hib hpos hprev
      have hbad : ¬good i := by
        intro hg
        have := hgood i (by omega) hib hg
        linarith
      have hib' : i < b := by
        by_contra h
        have : i = b := by omega
        subst i
        exact hbad hb
      have hc := hconv i hai hib' hbad
      have hnext : f i < f (i+1) := by linarith
      have hk' : b-(i+1) < k := by omega
      have heq : i+1-1 = i := by omega
      apply ih (b-(i+1)) hk' (i+1) rfl (by omega) (by omega) (by linarith)
      simpa only [heq] using hnext
  intro i hai hib
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_contra h
    have hp : 0 < f i := by linarith
    have hia : a < i := by
      by_contra hh
      have : i = a := by omega
      subst i
      have := hgood a (by omega) hab ha
      linarith
    have hm : f (i-1) ≤ 0 := ih (i-1) (by omega) (by omega) (by omega)
    exact hforward (b-i) i rfl hia hib hp (by linarith)

/-- Scalar two-coordinate propagation, without any restriction on `γ`. -/
theorem propagate_pair (n : ℕ) (old : ℕ → Prop) (D : ℕ → ℕ → ℝ) (γ : ℝ)
    (h0 : old 0) (hn : old n) (hsym : ∀ i j, D i j = D j i)
    (hdiag : ∀ i, D i i = 0)
    (hbase : ∀ i j : ℕ, i ≤ j → j ≤ n → old i → old j →
      γ*((j:ℝ)-(i:ℝ)) ≤ D i j)
    (hstep : ∀ i j : ℕ, 0 < i → i < n → j ≤ n → ¬old i → i ≠ j →
      D (i-1) j + D (i+1) j ≤ 2*D i j) :
    ∀ i j : ℕ, i ≤ j → j ≤ n → γ*((j:ℝ)-(i:ℝ)) ≤ D i j := by
  have hleft : ∀ j, j ≤ n → old j → ∀ i, i ≤ j → γ*((j:ℝ)-(i:ℝ)) ≤ D i j := by
    intro j hj hjold
    let f : ℕ → ℝ := fun i => γ*((j:ℝ)-(i:ℝ))-D i j
    have hmax := discrete_maximum 0 j old f (by omega) h0 hjold
      (by
        intro i hi hij hiold
        dsimp [f]
        linarith [hbase i j hij hj hiold hjold])
      (by
        intro i hi hij hiold
        have hs := hstep i j (by omega) (by omega) hj hiold (by omega)
        have hcast : ((i-1:ℕ):ℝ) + 1 = i := by
          have he : i-1+1=i := by omega
          exact_mod_cast he
        have hplus : ((i+1:ℕ):ℝ) = (i:ℝ)+1 := by simp only [Nat.cast_add, Nat.cast_one]
        dsimp [f]
        have hprev : ((i-1:ℕ):ℝ) = (i:ℝ)-1 := by linarith
        rw [hprev, hplus]
        linarith)
    intro i hi
    have := hmax i (by omega) hi
    dsimp [f] at this
    linarith
  intro i j hij hj
  let good : ℕ → Prop := fun k => old k ∨ k = i
  let f : ℕ → ℝ := fun k => γ*((k:ℝ)-(i:ℝ))-D i k
  have hmax := discrete_maximum i n good f (by omega) (Or.inr rfl) (Or.inl hn)
    (by
      intro k hik hkn hk
      rcases hk with hk | rfl
      · have hb := hleft k hkn hk i hik
        dsimp [f]
        linarith
      · dsimp [f]
        rw [hdiag]
        simp)
    (by
      intro k hik hkn hk
      have hkold : ¬old k := fun h => hk (Or.inl h)
      have hki : k ≠ i := by omega
      have hs := hstep k i (by omega) hkn (by omega) hkold hki
      rw [hsym (k-1) i, hsym (k+1) i, hsym k i] at hs
      have hcast : ((k-1:ℕ):ℝ) + 1 = k := by
        have he : k-1+1=k := by omega
        exact_mod_cast he
      have hplus : ((k+1:ℕ):ℝ) = (k:ℝ)+1 := by simp only [Nat.cast_add, Nat.cast_one]
      dsimp [f]
      have hprev : ((k-1:ℕ):ℝ) = (k:ℝ)-1 := by linarith
      rw [hprev, hplus]
      linarith)
  have := hmax j hij hj
  dsimp [f] at this
  linarith

end PathPrinting.GraphFlow
