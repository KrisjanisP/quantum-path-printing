module

public import PathPrinting.Switch
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace PathPrinting.Switch

open scoped Pointwise

def coord (x : (ℕ × ℕ) × (ℕ × ℕ)) (i : Fin 4) : ℕ :=
  if i = 0 then x.1.1 else if i = 1 then x.1.2 else if i = 2 then x.2.1 else x.2.2

def oneCompletion (q : ℕ) (i : Fin 4) (v : ℕ) :=
  (arms q).filter (fun x => coord x i = v)

def twoCompletions (q : ℕ) (i j : Fin 4) (v w : ℕ) :=
  (arms q).filter (fun x => coord x i = v ∧ coord x j = w)

lemma arm_coord_mem {q : ℕ} {x : (ℕ × ℕ) × (ℕ × ℕ)} (hx : x ∈ arms q)
    (i : Fin 4) : coord x i ∈ J q := by
  simp only [arms, Finset.mem_filter, Finset.mem_product, J, Finset.mem_range] at hx ⊢
  fin_cases i <;> simp [coord] <;> omega

lemma coords_determine {q : ℕ} {x y : (ℕ × ℕ) × (ℕ × ℕ)}
    (hx : x ∈ arms q) (hy : y ∈ arms q) (i j k : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : coord x i = coord y i) (hj : coord x j = coord y j)
    (hk : coord x k = coord y k) : x = y := by
  simp only [arms, Finset.mem_filter, Finset.mem_product, J, Finset.mem_range] at hx hy
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases y with ⟨⟨e,f⟩,⟨g,h⟩⟩
  simp only [Prod.mk.injEq]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [coord] at * <;> (repeat' constructor) <;> omega

lemma one_bound_aux (q : ℕ) (i j k : Fin 4) (v : ℕ)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (oneCompletion q i v).card ≤ (q+1)^2 := by
  have h := Finset.card_le_card_of_injOn
    (s := oneCompletion q i v) (t := J q ×ˢ J q)
    (fun x => (coord x j, coord x k))
    (by
      intro x hx
      simp only [Finset.mem_coe, oneCompletion, Finset.mem_filter] at hx
      exact Finset.mem_product.mpr ⟨arm_coord_mem hx.1 j, arm_coord_mem hx.1 k⟩)
    (by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, oneCompletion, Finset.mem_filter] at hx hy
      exact coords_determine hx.1 hy.1 i j k hij hik hjk
        (hx.2.trans hy.2.symm) (congrArg Prod.fst hxy) (congrArg Prod.snd hxy))
  simpa [J, pow_two] using h

lemma two_bound_aux (q : ℕ) (i j k : Fin 4) (v w : ℕ)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (twoCompletions q i j v w).card ≤ q+1 := by
  have h := Finset.card_le_card_of_injOn
    (s := twoCompletions q i j v w) (t := J q)
    (fun x => coord x k)
    (by
      intro x hx
      simp only [Finset.mem_coe, twoCompletions, Finset.mem_filter] at hx
      exact arm_coord_mem hx.1 k)
    (by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, twoCompletions, Finset.mem_filter] at hx hy
      exact coords_determine hx.1 hy.1 i j k hij hik hjk
        (hx.2.1.trans hy.2.1.symm) (hx.2.2.trans hy.2.2.symm) hxy)
  simpa [J] using h

lemma one_completion_bound (q : ℕ) (i : Fin 4) (v : ℕ) :
    (oneCompletion q i v).card ≤ (q+1)^2 := by
  fin_cases i
  · exact one_bound_aux q 0 1 2 v (by decide) (by decide) (by decide)
  · exact one_bound_aux q 1 0 2 v (by decide) (by decide) (by decide)
  · exact one_bound_aux q 2 0 1 v (by decide) (by decide) (by decide)
  · exact one_bound_aux q 3 0 1 v (by decide) (by decide) (by decide)

lemma two_completion_bound (q : ℕ) (i j : Fin 4) (v w : ℕ) (hij : i ≠ j) :
    (twoCompletions q i j v w).card ≤ q+1 := by
  fin_cases i <;> fin_cases j <;> norm_num at hij <;>
    first
    | exact two_bound_aux q _ _ 0 v w (by decide) (by decide) (by decide)
    | exact two_bound_aux q _ _ 1 v w (by decide) (by decide) (by decide)
    | exact two_bound_aux q _ _ 2 v w (by decide) (by decide) (by decide)

/-- The total number of proposals is at least half the cube of the side length. -/
lemma arms_lower (q : ℕ) : (q+1)^3 ≤ 2*(arms q).card := by
  have h := counting_bound q
  rw [← arms_card] at h
  have hm : 2*q+1 ≤ 2*(q+1) := by omega
  have h' := Nat.le_trans h (Nat.mul_le_mul_right (arms q).card hm)
  apply Nat.le_of_mul_le_mul_left (c := q+1) _ (by omega)
  nlinarith [h']

lemma one_marginal_count (q : ℕ) (i : Fin 4) (v : ℕ) :
    (oneCompletion q i v).card * (q+1) ≤ 2*(arms q).card := by
  have h := Nat.mul_le_mul_right (q+1) (one_completion_bound q i v)
  have hl := arms_lower q
  nlinarith

lemma two_marginal_count (q : ℕ) (i j : Fin 4) (v w : ℕ) (hij : i ≠ j) :
    (twoCompletions q i j v w).card * (q+1)^2 ≤ 2*(arms q).card := by
  have h := Nat.mul_le_mul_right ((q+1)^2) (two_completion_bound q i j v w hij)
  have hl := arms_lower q
  nlinarith

lemma arms_card_pos (q : ℕ) : 0 < (arms q).card := by
  have h := arms_lower q
  have hq : 0 < (q+1)^3 := by positivity
  omega

/-- Under the uniform proposal law, any one specified coordinate has this bound. -/
lemma one_marginal_real (q : ℕ) (i : Fin 4) (v : ℕ) :
    ((oneCompletion q i v).card : ℝ) / ((arms q).card : ℝ) ≤
      2 / ((q+1 : ℕ) : ℝ) := by
  have h : ((oneCompletion q i v).card : ℝ) * ((q+1 : ℕ) : ℝ) ≤
      2*((arms q).card : ℝ) := by
    exact_mod_cast one_marginal_count q i v
  have hs : 0 < ((arms q).card : ℝ) := by exact_mod_cast arms_card_pos q
  have hq : 0 < ((q+1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q+1 by omega)
  exact (div_le_div_iff₀ hs hq).2 h

/-- The analogous bound holds for every pair of distinct coordinates. -/
lemma two_marginal_real (q : ℕ) (i j : Fin 4) (v w : ℕ) (hij : i ≠ j) :
    ((twoCompletions q i j v w).card : ℝ) / ((arms q).card : ℝ) ≤
      2 / ((q+1 : ℕ) : ℝ)^2 := by
  have h : ((twoCompletions q i j v w).card : ℝ) * ((q+1 : ℕ) : ℝ)^2 ≤
      2*((arms q).card : ℝ) := by
    exact_mod_cast two_marginal_count q i j v w hij
  have hs : 0 < ((arms q).card : ℝ) := by exact_mod_cast arms_card_pos q
  have hq : 0 < ((q+1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q+1 by omega)
  exact (div_le_div_iff₀ hs (pow_pos hq _)).2 h

/-- The formula from the manuscript, with natural counts coerced to reals. -/
noncomputable def rho (q : ℕ) : ℝ :=
  ((S q : ℝ) / (((2*q+1 : ℕ) : ℝ) * ((q+1 : ℕ) : ℝ)^2)) *
    (((q+1 : ℕ) : ℝ) / ((2*q+1 : ℕ) : ℝ))^4

lemma rho_lower (q : ℕ) : (1 : ℝ)/64 ≤ rho q := by
  have h : (((2*q+1)*(q+1)^2)*(2*q+1)^4 : ℕ) ≤ 64*(S q)*(q+1)^4 :=
    acceptance_bound q
  have hr : (((2*q+1 : ℕ) : ℝ) * ((q+1 : ℕ) : ℝ)^2) *
      ((2*q+1 : ℕ) : ℝ)^4 ≤ 64*(S q : ℝ)*((q+1 : ℕ) : ℝ)^4 := by
    exact_mod_cast h
  have hm : 0 < ((2*q+1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2*q+1 by omega)
  have hq : 0 < ((q+1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q+1 by omega)
  have he : rho q = ((S q : ℝ) * ((q+1 : ℕ) : ℝ)^4) /
      ((((2*q+1 : ℕ) : ℝ) * ((q+1 : ℕ) : ℝ)^2) * ((2*q+1 : ℕ) : ℝ)^4) := by
    unfold rho
    field_simp
  rw [he]
  apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
  nlinarith [hr]

end PathPrinting.Switch
