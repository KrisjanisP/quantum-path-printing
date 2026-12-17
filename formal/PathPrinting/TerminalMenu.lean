module

public import PathPrinting.TimedTree
public import PathPrinting.PaidStart

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Terminal

open Schedule Finset

abbrev Matrix (I : Type) (J : ℕ) := I → Index J → ℝ

def menu (I : Type) (J n : ℕ) : Menu (Matrix I J) where
  Index := I × Index J
  Answer _ := ℝ
  read u e := e u.1 u.2
  price u := n*steps (tick u.2.1.val) 10

variable {J : ℕ}

def upTo (n : ℕ) (o : Option (Fin (J+1))) :=
  ∑ i ∈ Iic (o.getD (Fin.last J)), n*steps (tick i.val) 10

def extra (n : ℕ) (o : Option (Fin (J+1))) :=
  n*steps (tick (o.getD (Fin.last J)).val) 10

theorem powers_split (e : Index J → ℝ) (n : ℕ) :
    let o := first e (1/128)
    powers n e = upTo n o + extra n o := by
  intro o
  let j := o.getD (Fin.last J)
  have he : upTo n o = n * (∑ i ∈ range (j.val+1), steps (tick i) 10) := by
    rw [upTo,Finset.mul_sum]
    apply Finset.sum_bij (fun i _ => i.val)
    · intro i hi
      have hle : i ≤ j := mem_Iic.mp hi
      exact mem_range.mpr (Nat.lt_succ_of_le hle)
    · intro a _ b _ hab; exact Fin.ext hab
    · intro i hi
      have h := mem_range.mp hi
      have hi' := j.isLt
      exact ⟨⟨i,by omega⟩,mem_Iic.mpr (Nat.le_of_lt_succ h),rfl⟩
    · intro i _; rfl
  rw [powers,work,Nat.mul_add,he,one_mul]
  rfl

/-- Read a threshold crossing using the same ordered search as for
calibration, with negated data and the final index as fallback. -/
theorem crossing_first (e : Fin (J+1) → ℝ) :
    (first (K := J) (fun u => -e u.1) (-(1/2))).getD (Fin.last J) = crossing e := by
  classical
  unfold crossing
  split
  · rename_i h
    let i : Fin (J+1) := ⟨Nat.find h,Nat.lt_succ_of_le (Nat.find_spec h).1⟩
    have ha : 1/2 ≤ e i := (Nat.find_spec h).2
    have he : first (K := J) (fun u => -e u.1) (-(1/2)) = some i := by
      apply first_eq
      · exact neg_le_neg ha
      · intro j hj
        have hn : e j < 1/2 := lt_of_not_ge (fun hx =>
          hj.not_ge (show Nat.find h ≤ j.val from Nat.find_min' h ⟨Nat.le_of_lt_succ j.isLt,hx⟩))
        exact neg_lt_neg hn
    rw [he]
    rfl
  · rename_i h
    have hnone : ¬ (accepted (K := J) (fun u => -e u.1) (-(1/2))).Nonempty := by
      rintro ⟨i,hi⟩
      have hle : -e i ≤ -(1/2) := (mem_filter.mp hi).2
      exact h ⟨i.val,Nat.le_of_lt_succ i.isLt,neg_le_neg_iff.mp hle⟩
    rw [first,dite_eq_right hnone]
    rfl

end PathPrinting.Forest.Terminal
