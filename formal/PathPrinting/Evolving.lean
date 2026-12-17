module

public import PathPrinting.FlagEnergy

@[expose] public section
noncomputable section
namespace PathPrinting.Comparison

variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

structure Evolves (R : H → G → Prop) (U : H →L[ℝ] H) (W : G →L[ℝ] G) : Prop where
  zero : R 0 0
  add : ∀ {x y x' y'}, R x y → R x' y' → R (x + x') (y + y')
  smul : ∀ (c : ℝ) {x y}, R x y → R (c • x) (c • y)
  step : ∀ {x y}, R x y → R (U x) (W y)

private theorem related_sum {R : H → G → Prop} {U : H →L[ℝ] H}
    {W : G →L[ℝ] G} (h : Evolves R U W) {ι : Type} (s : Finset ι)
    (a : ι → H) (b : ι → G) (hab : ∀ i ∈ s, R (a i) (b i)) :
    R (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact h.add (hab i (Finset.mem_insert_self i s))
      (ih (fun j hj => hab j (Finset.mem_insert_of_mem hj)))

private theorem related_power {R : H → G → Prop} {U : H →L[ℝ] H}
    {W : G →L[ℝ] G} (h : Evolves R U W) (n : ℕ) {x : H} {y : G}
    (hxy : R x y) : R ((U^n) x) ((W^n) y) := by
  induction n with
  | zero => simpa using hxy
  | succ n ih =>
    simpa only [pow_succ', mul_apply_eq_comp, Function.comp_apply] using h.step ih

private theorem related_mix {R : H → G → Prop} {U : H →L[ℝ] H}
    {W : G →L[ℝ] G} (h : Evolves R U W) {n : ℕ}
    (M : Fin n → Fin n → ℝ) (A : Fin n → H →L[ℝ] H)
    (B : Fin n → G →L[ℝ] G) (x : H) (y : G)
    (hab : ∀ i, R (A i x) (B i y)) (j : Fin n) :
    R (mix M A j x) (mix M B j y) := by
  simp only [mix, sum_apply, smul_apply]
  exact related_sum h Finset.univ _ _ (fun i _ => h.smul (M j i) (hab i))

private theorem related_gate {R : H → G → Prop} {U : H →L[ℝ] H}
    {W : G →L[ℝ] G} (h : Evolves R U W) {n : ℕ} (m k : ℕ)
    (A : Fin n → H →L[ℝ] H) (B : Fin n → G →L[ℝ] G) (x : H) (y : G)
    (hab : ∀ i, R (A i x) (B i y)) (j : Fin n) :
    R (gate m k U A j x) (gate m k W B j y) := by
  by_cases hj : j.val < m
  · simpa [gate, hj, mul_apply_eq_comp] using related_power h (2^k) (hab j)
  · simpa [gate, hj] using hab j

private theorem related_flagged {R : H → G → Prop} {U : H →L[ℝ] H}
    {W : G →L[ℝ] G} (h : Evolves R U W) {n : ℕ} [NeZero n]
    (A : Fin n → H →L[ℝ] H) (B : Fin n → G →L[ℝ] G) (x : H) (y : G)
    (hab : ∀ i, R (A i x) (B i y)) (f : Bool) (j : Fin n) :
    R (flagged A f j x) (flagged B f j y) := by
  unfold flagged
  split
  · exact hab j
  · simpa using h.zero

private theorem related_run {R : H → G → Prop} {U : H →L[ℝ] H}
    {W : G →L[ℝ] G} (h : Evolves R U W) (b k : ℕ) (z : ℝ)
    (x : H) (y : G) (A : Fin (2^b) → H →L[ℝ] H)
    (B : Fin (2^b) → G →L[ℝ] G) (hab : ∀ i, R (A i x) (B i y))
    (f : Fin k → Bool) (j : Fin (2^b)) :
    R (run b z U (hadamard b) k A f j x)
      (run b z W (hadamard b) k B f j y) := by
  induction k generalizing A B with
  | zero => simpa [run] using hab j
  | succ k ih =>
    have hs : ∀ i, R
        (mix (hadamard b) (gate (dyadicNumerator b z k) k U
          (mix (hadamard b) A)) i x)
        (mix (hadamard b) (gate (dyadicNumerator b z k) k W
          (mix (hadamard b) B)) i y) := by
      intro i
      apply related_mix h
      intro l
      apply related_gate h
      intro t
      exact related_mix h _ _ _ _ _ hab t
    simp only [run]
    split
    · split
      · exact related_flagged h _ _ _ _ hs true j
      · simpa using h.zero
    · exact ih _ _ (fun i => related_flagged h _ _ _ _ hs false i) (Fin.tail f)

theorem Evolves.blank_run {R : H → G → Prop} {U : H →L[ℝ] H}
    {W : G →L[ℝ] G} (h : Evolves R U W) (b k : ℕ) (z : ℝ)
    {x : H} {y : G} (hxy : R x y) (f : Fin k → Bool) (j : Fin (2^b)) :
    R (run b z U (hadamard b) k blank f j x)
      (run b z W (hadamard b) k blank f j y) := by
  apply related_run h b k z x y
  intro i
  by_cases hi : i = 0
  · simpa [blank, hi] using hxy
  · simpa [blank, hi] using h.zero

end PathPrinting.Comparison
