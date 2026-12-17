module

public import PathPrinting.Adversary

@[expose] public section
namespace PathPrinting.Hidden

open scoped BigOperators

inductive Tree (I A R : Type) : ℕ → Type where
  | stop {T} : R → Tree I A R T
  | ask {T} : I → (A → Tree I A R T) → Tree I A R (T+1)

variable {I A R : Type} {T : ℕ}

def Tree.run : {T : ℕ} → (d : Tree I A R T) → (oracle : I → A) → R
  | _, .stop r, _ => r
  | _, .ask i k, oracle => (k (oracle i)).run oracle

noncomputable def win (a r : R) : ℝ := by
  classical
  exact if a = r then 1 else 0

/-- Sum the query fees along the run, including repeated visits. -/
private def Tree.count : {T : ℕ} → Tree I A R T → (I → A) → (I → ℝ) → ℝ
  | _, .stop _, _, _ => 0
  | _, .ask i k, oracle, fee => fee i + (k (oracle i)).count oracle fee

private theorem Tree.count_nonneg (d : Tree I A R T) (oracle : I → A)
    (fee : I → ℝ) (hp : ∀ i, 0 ≤ fee i) : 0 ≤ d.count oracle fee := by
  induction d with
  | stop => simp [Tree.count]
  | ask i k ih => exact add_nonneg (hp i) (ih (oracle i))

private theorem Tree.sum_count {D : Type} [Fintype D] (d : Tree I A R T)
    (oracle : I → A) (fee : D → I → ℝ) (L : ℝ) (hn : 0 ≤ L)
    (hs : ∀ i, ∑ a, fee a i ≤ L) : ∑ a, d.count oracle (fee a) ≤ (T : ℝ)*L := by
  induction d with
  | @stop T r => simpa [Tree.count] using (mul_nonneg (Nat.cast_nonneg T) hn)
  | ask i k ih =>
    simp only [Tree.count, Finset.sum_add_distrib, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_comm (∑ a, fee a i)]
    exact add_le_add (ih (oracle i)) (hs i)

/-- When the outputs differ, the first differing oracle answer charges the two runs together. -/
private theorem Tree.charge {X D : Type} (d : Tree I A R T)
    (O : X → I → A) (e : X × D ≃ X × D) (fee : X × D → I → ℝ)
    (hp : ∀ z i, 0 ≤ fee z i)
    (hc : ∀ z i, O z.1 i ≠ O (e z).1 i → 1 ≤ fee z i + fee (e z) i)
    (z : X × D) (h : d.run (O z.1) ≠ d.run (O (e z).1)) :
    1 ≤ d.count (O z.1) (fee z) + d.count (O (e z).1) (fee (e z)) := by
  induction d with
  | stop => exact (h rfl).elim
  | ask i k ih =>
    simp only [Tree.run] at h
    simp only [Tree.count]
    by_cases he : O z.1 i = O (e z).1 i
    · rw [← he] at h ⊢
      linarith only [ih (O z.1 i) h, hp z i, hp (e z) i]
    · have h₁ := (k (O z.1 i)).count_nonneg (O z.1) (fee z) (hp z)
      have h₂ := (k (O (e z).1 i)).count_nonneg (O (e z).1) (fee (e z)) (hp (e z))
      linarith only [hc z i he, h₁, h₂]

/-- Bound the total success of a decision tree by fees for distinguishing rivals. -/
theorem Tree.weighted {X D : Type} [Fintype X] [Fintype D]
    (O : X → I → A) (answer : X → R) (e : X × D ≃ X × D) (fee : X × D → I → ℝ)
    (L : ℝ) (hn : 0 ≤ L) (hp : ∀ z i, 0 ≤ fee z i) (hs : ∀ x i, ∑ a, fee (x,a) i ≤ L)
    (hc : ∀ z i, O z.1 i ≠ O (e z).1 i → 1 ≤ fee z i + fee (e z) i)
    (hne : ∀ z, answer z.1 ≠ answer (e z).1) (d : Tree I A R T) :
    2*(Fintype.card D:ℝ)*(∑ x, win (d.run (O x)) (answer x)) ≤
      (Fintype.card X:ℝ)*((Fintype.card D:ℝ)+2*T*L) := by
  classical
  let w : X → ℝ := fun x => win (d.run (O x)) (answer x)
  let c : X × D → ℝ := fun z => d.count (O z.1) (fee z)
  have hpoint (z : X × D) : w z.1 + w (e z).1 ≤ 1 + c z + c (e z) := by
    have hc₁ : 0 ≤ c z := d.count_nonneg _ _ (hp z)
    have hc₂ : 0 ≤ c (e z) := d.count_nonneg _ _ (hp (e z))
    by_cases hx : d.run (O z.1) = answer z.1 <;>
      by_cases hy : d.run (O (e z).1) = answer (e z).1 <;>
      simp only [w, win, hx, hy, ite_true, ite_false] <;> try linarith only [hc₁, hc₂]
    have hcharge : 1 ≤ c z + c (e z) :=
      d.charge O e fee hp hc z (fun he => hne z (hx.symm.trans (he.trans hy)))
    linarith only [hcharge]
  have hwe : (∑ z, w (e z).1) = ∑ z : X × D, w z.1 :=
    e.sum_comp (fun z => w z.1)
  have hce : (∑ z, c (e z)) = ∑ z, c z := e.sum_comp c
  have hw : (∑ z : X × D, w z.1) = (Fintype.card D : ℝ) * ∑ x, w x := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    simp [nsmul_eq_mul]
  have hcount : (∑ z, c z) ≤ (Fintype.card X : ℝ) * ((T : ℝ)*L) := by
    rw [Fintype.sum_prod_type]
    calc
      ∑ x, ∑ a, c (x,a) ≤ ∑ _x : X, (T : ℝ)*L :=
        Finset.sum_le_sum (fun x _ => d.sum_count (O x) (fun a => fee (x,a)) L hn (hs x))
      _ = _ := by simp [nsmul_eq_mul]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun z _ => hpoint z)
  simp only [Finset.sum_add_distrib, hwe, hce, hw, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Fintype.card_prod, Nat.cast_mul] at hsum
  change 2*(Fintype.card D:ℝ)*(∑ x, w x) ≤
    (Fintype.card X:ℝ)*((Fintype.card D:ℝ)+2*T*L)
  linarith only [hsum, hcount]

end PathPrinting.Hidden
