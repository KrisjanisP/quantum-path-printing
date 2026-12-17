module

public import PathPrinting.RevealRow

@[expose] public section
noncomputable section
namespace PathPrinting

open scoped Classical ENNReal
variable {I J R X Y : Type} [Fintype I] [Fintype J] [Fintype R]

def setLeft (i : I) (x : X) (d : (I → X) × Y) :=
  (Function.update d.1 i x,d.2)

theorem left_resample {m : PMF ((I → X) × Y)} (p : I → PMF X)
    (r : Y → ℝ≥0∞) (hf : ∀ d, m d = (∏ i, p i (d.1 i)) * r d.2) (i : I) :
    (p i).bind (fun x => m.map (setLeft i x)) = m := by
  apply resample _ _ (fun d => d.1 i)
  · intros; simp [setLeft]
  · intros; simp [setLeft]
  · intro x d
    rw [hf,hf]
    simp only [setLeft,← mul_assoc]
    rw [factor_swap (fun j => p j) i d.1 x]

def setRight (j : J) (t : R) (y : Y) (d : X × (J → R → Y)) :=
  (d.1,Function.update d.2 j (Function.update (d.2 j) t y))

omit [Fintype J] [Fintype R] in
theorem setRight_other {j j' : J} {t t' : R} (h : (j',t') ≠ (j,t))
    (y : Y) (d : X × (J → R → Y)) :
    (setRight j t y d).2 j' t' = d.2 j' t' := by
  by_cases e : j' = j
  · subst j'
    have ht : t' ≠ t := fun ht => h (by rw [ht])
    simp only [setRight,Function.update_self,Function.update_of_ne ht]
  · simp only [setRight,Function.update_of_ne e]

theorem right_resample {m : PMF (X × (J → R → Y))} (p : J → PMF Y)
    (l : X → ℝ≥0∞) (hf : ∀ d, m d = l d.1 * (∏ j, ∏ t, p j (d.2 j t)))
    (j : J) (t : R) :
    (p j).bind (fun y => m.map (setRight j t y)) = m := by
  apply resample _ _ (fun d => d.2 j t)
  · intros; simp [setRight]
  · intros; simp [setRight]
  · intro y d
    rw [hf,hf]
    let b := setRight j t y d
    have h (z : X × (J → R → Y)) :
        (∏ a, ∏ i, p a (z.2 a i)) =
          (∏ i, p j (z.2 j i)) * ∏ a ∈ Finset.univ.erase j, ∏ i, p a (z.2 a i) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    have he : (∏ a ∈ Finset.univ.erase j, ∏ i, p a (b.2 a i)) =
        ∏ a ∈ Finset.univ.erase j, ∏ i, p a (d.2 a i) := by
      apply Finset.prod_congr rfl
      intro a ha
      simp only [b,setRight,Function.update_of_ne (Finset.mem_erase.mp ha).1]
    rw [h b,h d,he]
    simp only [b,setRight,Function.update_self]
    rw [mul_left_comm _ (l d.1),mul_left_comm (p j y) (l d.1),← mul_assoc (p j _),
      ← mul_assoc (p j y),factor_swap (fun _ : R => p j) t (d.2 j) y]

end PathPrinting
