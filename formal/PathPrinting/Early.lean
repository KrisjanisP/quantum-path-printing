module

public import PathPrinting.RetryTape
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
noncomputable section
namespace PathPrinting.SeedWalk

open MeasureTheory
variable {A : Type} [Fintype A] [Nonempty A] {k : ℕ}

lemma chance_cons (S : Set A) (F : Set (Fin k → A)) :
    chance {w : Fin (k+1) → A | w 0 ∈ S ∧ Fin.tail w ∈ F} = chance S * chance F := by
  classical
  let g (a : A) (w : Fin k → A) : ℝ := if a ∈ S ∧ w ∈ F then 1 else 0
  have h (a : A) : avg (g a) = (if a ∈ S then 1 else 0) * chance F := by
    by_cases ha : a ∈ S
    · simp [g,ha,chance_avg]
    · simp [g,ha,avg_const]
  rw [chance_avg,avg_cons]
  have he : avg (fun a => avg (g a)) = chance S * chance F := by
    simp only [h]
    rw [chance_avg S]
    unfold avg
    rw [← Finset.sum_mul]
    ring
  simpa only [g,Set.mem_ofPred_eq,Fin.cons_zero,Fin.tail_cons] using he

omit [Nonempty A] in
lemma chance_cover (E F H : Set A) (h : H ⊆ E ∪ F) :
    chance H ≤ chance E + chance F := by
  let _ : MeasurableSpace A := ⊤
  exact (measureReal_mono h).trans (measureReal_union_le E F)

/-- A bad draw was reached: there was no acceptance strictly before it.
This includes bad draws that would themselves be rejected. -/
def early (S B : Set A) (k : ℕ) : Set (Fin k → A) :=
  {w | ∃ j, w j ∈ B ∧ ∀ i < j, w i ∉ S}

theorem early_le (S B : Set A) (hs : 1/2 ≤ chance S) (k : ℕ) :
    chance (early S B k) ≤ 2*chance B := by
  have hb : 0 ≤ chance B := by rw [chance_eq]; positivity
  have hhalf : chance Sᶜ ≤ 1/2 := by
    have h := chance_no_success S hs 1
    rw [← pow_one (chance Sᶜ),← chance_all]
    simpa [not_exists] using h
  induction k with
  | zero =>
    have hz : early S B 0 = ∅ := by ext w; simp [early]
    rw [hz,chance_avg]
    simp only [Set.notMem_empty,ite_false,avg_const]
    positivity
  | succ k ih =>
    let F : Set (Fin k → A) := Set.univ
    have hF : chance F = 1 := by simp [F,chance_avg,avg_const]
    have hsub : early S B (k+1) ⊆
        {w : Fin (k+1) → A | w 0 ∈ B ∧ Fin.tail w ∈ F} ∪
        {w : Fin (k+1) → A | w 0 ∈ Sᶜ ∧ Fin.tail w ∈ early S B k} := by
      rintro w ⟨j,hb,hl⟩
      cases j using Fin.cases with
      | zero => exact Or.inl ⟨hb,Set.mem_univ _⟩
      | succ j =>
        exact Or.inr ⟨hl 0 (Fin.succ_pos j), j, hb, fun i hi => hl i.succ (Nat.succ_lt_succ hi)⟩
    have h := chance_cover _ _ _ hsub
    rw [chance_cons,chance_cons,hF,mul_one] at h
    have h0 : 0 ≤ chance (early S B k) := by rw [chance_eq]; positivity
    exact h.trans (by linarith [mul_le_mul hhalf ih h0 (by norm_num : (0:ℝ) ≤ 1/2)])

def Reliable (S B : Set A) (w : Fin k → A) : Prop :=
  ∃ j, w j ∈ S ∧ (∀ i < j, w i ∉ S) ∧ (∀ i ≤ j, w i ∉ B)

theorem reliable_le (S B : Set A) (hs : 1/2 ≤ chance S) (k : ℕ) :
    chance {w : Fin k → A | ¬ Reliable S B w} ≤ 1/(2:ℝ)^k + 2*chance B := by
  classical
  refine (chance_cover {w : Fin k → A | ¬ ∃ j, w j ∈ S} (early S B k) _ ?_).trans
    (add_le_add (chance_no_success S hs k) (early_le S B hs k))
  intro w h
  by_cases he : ∃ j, w j ∈ S
  · right
    let s := Finset.univ.filter fun j => w j ∈ S
    have hne : s.Nonempty := by simpa [Finset.Nonempty,s] using he
    let j := s.min' hne
    have hmin : ∀ i < j, w i ∉ S := by
      intro i hi his
      exact hi.not_ge (Finset.min'_le s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,his⟩))
    by_contra hb
    exact h ⟨j,(Finset.mem_filter.mp (s.min'_mem hne)).2,hmin,
      fun i hi hbad => hb ⟨i,hbad,fun l hl => hmin l (hl.trans_le hi)⟩⟩
  exact Or.inl he

end PathPrinting.SeedWalk
