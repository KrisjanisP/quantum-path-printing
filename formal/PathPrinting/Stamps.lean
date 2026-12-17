module

public import PathPrinting.Anchor

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.CutPlan

variable {V : Type} {G : SimpleGraph V} (Q : CutPlan G)

/-- Zero means active; a positive stamp is the first disabled child level. -/
abbrev Stamps := Fin Q.L → ℕ

def mark (A : Q.Stamps) (i : ℕ) (D : Finset (Fin Q.L)) : Q.Stamps := by
  classical
  exact fun j => if A j = 0 ∧ j ∈ D then i+1 else A j

def rewind (A : Q.Stamps) (i : ℕ) : Q.Stamps :=
  fun j => if A j ≤ i then A j else 0

def stamps (σ : Q.Seeds) (v : V) : ℕ → Q.Stamps
  | 0 => fun _ => 0
  | i+1 => Q.mark (stamps σ v i) i (Q.state σ v (i+1)).disabled

def marked (A : Q.Stamps) (i : ℕ) : Finset (Fin Q.L) := by
  classical
  exact Finset.univ.filter fun j => Q.rewind A i j ≠ 0

theorem stamps_le (σ : Q.Seeds) (v : V) (i : ℕ) (j : Fin Q.L) :
    Q.stamps σ v i j ≤ i := by
  induction i with
  | zero => simp [stamps]
  | succ i ih =>
    simp only [stamps, mark]
    split <;> omega

theorem rewind_stamps (σ : Q.Seeds) (v : V) {i k : ℕ} (h : i ≤ k) :
    Q.rewind (Q.stamps σ v k) i = Q.stamps σ v i := by
  induction k with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ k ih =>
    by_cases hik : i = k+1
    · subst i
      funext j
      simp [rewind, Q.stamps_le]
    · have hik' : i ≤ k := by omega
      have he := ih hik'
      funext j
      have hj := congrFun he j
      have hb := Q.stamps_le σ v k j
      simp only [stamps, mark, rewind] at hj ⊢
      split <;> simp_all

theorem marked_stamps (σ : Q.Seeds) (v : V) {i k : ℕ} (h : i ≤ k) :
    Q.marked (Q.stamps σ v k) i = (Q.state σ v i).disabled := by
  classical
  unfold marked
  rw [Q.rewind_stamps σ v h]
  induction i with
  | zero => simp [stamps, state]
  | succ i ih =>
    apply Finset.ext
    intro j
    have hmono : (Q.state σ v i).disabled ⊆ (Q.state σ v (i+1)).disabled := by
      intro j hj
      simp [state, update, hj]
    have hj : Q.stamps σ v i j ≠ 0 ↔ j ∈ (Q.state σ v i).disabled := by
      simpa using Finset.ext_iff.mp (ih (by omega)) j
    rw [Finset.mem_filter_univ]
    simp only [stamps, mark]
    split <;> simp_all
    grind

end PathPrinting.Forest.CutPlan
