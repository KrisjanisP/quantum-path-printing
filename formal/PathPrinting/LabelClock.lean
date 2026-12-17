module

public import PathPrinting.QueryMenu
public import PathPrinting.DialoguePool

@[expose] public section
noncomputable section
open scoped Classical

namespace PathPrinting.Forest.Search

open Schedule Dialogue
variable {V I : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

def labelClock (r n : ℕ) (a : I) (j : ℕ) : ℕ → Dialogue (Q.labelMenu I r n) (Option Q.Clock)
  | 0 => .stop none
  | fuel+1 =>
    if hj : j ≤ Q.K then
      let i : Q.Clock := ⟨j, Nat.lt_succ_of_le hj⟩
      .ask (a, .inl (i, false)) (fun (v : ℝ) =>
        if v ≤ 1/128 then .stop (some i) else labelClock r n a (j+1) fuel)
    else .stop none

def beginLabel (r n : ℕ) (a : I) := Q.labelClock r n a 0 (Q.K+1)

theorem labelClock_eval (r n : ℕ) (a : I) (j fuel : ℕ) (e : Q.Reports I r) :
    (Q.labelClock r n a j fuel).eval e = Q.scanClock (Q.fake a e) j fuel := by
  induction fuel generalizing j with
  | zero => rfl
  | succ fuel ih =>
    by_cases hj : j ≤ Q.K
    · simp only [labelClock, scanClock, dite_eq_left hj, Dialogue.eval, labelMenu, fake]
      by_cases h : e (a,.inl (⟨j, Nat.lt_succ_of_le hj⟩, false)) ≤ 1/128
      · simp only [one_div] at h
        simp [h, Dialogue.eval]
      · simp only [one_div] at h
        simp [h]
        exact ih (j+1)
    · simp [labelClock, scanClock, hj, Dialogue.eval]

theorem labelClock_work (r n : ℕ) (a : I) (j fuel : ℕ) (e : Q.Reports I r) :
    (Q.labelClock r n a j fuel).work e = Q.scanCharge n (Q.fake a e) j fuel := by
  induction fuel generalizing j with
  | zero => rfl
  | succ fuel ih =>
    by_cases hj : j ≤ Q.K
    · simp only [labelClock, scanCharge, dite_eq_left hj, Dialogue.work, labelMenu, fake]
      by_cases h : e (a,.inl (⟨j, Nat.lt_succ_of_le hj⟩, false)) ≤ 1/128
      · simp only [one_div] at h
        simp [h, Dialogue.work, slotPrice, ComponentTest.atClock]
      · simp only [one_div] at h
        simp [h, slotPrice, ComponentTest.atClock]
        exact ih (j+1)
    · simp [labelClock, scanCharge, hj, Dialogue.work]

theorem beginLabel_eval (r n : ℕ) (a : I) (e : Q.Reports I r) :
    (Q.beginLabel r n a).eval e = first (fun t => e (a,.inl t)) (1/128) := by
  rw [beginLabel, labelClock_eval]
  have h := Q.scan_spec n (Q.fake a e) 0 (Q.K+1) (by omega) (by simp)
  simpa [stop, slice, fake] using h.1

theorem beginLabel_work (r n : ℕ) (a : I) (e : Q.Reports I r) :
    (Q.beginLabel r n a).work e =
      prefixCost n (Q.endIndex (first (fun t => e (a,.inl t)) (1/128))+1) := by
  rw [beginLabel, labelClock_work]
  have h := Q.scan_spec n (Q.fake a e) 0 (Q.K+1) (by omega) (by simp)
  simpa [prefixCost, stop, slice, fake] using h.2

def labelClockPart (r n : ℕ) (a : I) (j : ℕ) : (Q.labelMenu I r n).Index → Prop
  | (b, .inl (i, _)) => b = a ∧ j ≤ i.val
  | _ => False

omit [Fintype V]

theorem labelClock_once (r n : ℕ) (a : I) (j fuel : ℕ) :
    (Q.labelClock r n a j fuel).Once (Q.labelClockPart r n a j) := by
  induction fuel generalizing j with
  | zero => trivial
  | succ fuel ih =>
    by_cases hj : j ≤ Q.K
    · simp only [labelClock, dite_eq_left hj, Dialogue.Once]
      refine ⟨by simp [labelClockPart], ?_⟩
      intro v
      split
      · trivial
      · apply (ih (j+1)).mono
        intro x hx
        refine ⟨?_, ?_⟩
        · rcases x with ⟨b, t⟩
          cases t <;> simp_all [labelClockPart]
          omega
        · intro he
          subst x
          simp [labelClockPart] at hx
    · simp [labelClock, hj, Dialogue.Once]

theorem beginLabel_once (r n : ℕ) (a : I) :
    (Q.beginLabel r n a).Once (fun z => ∃ t, z = (a,.inl t)) := by
  apply (Q.labelClock_once r n a 0 _).mono
  intro x hx
  rcases x with ⟨b, t⟩
  cases t with
  | inl t =>
    simp only [labelClockPart] at hx
    exact ⟨t, by rw [hx.1]⟩
  | inr t => simp [labelClockPart] at hx

theorem labelClock_size (r n : ℕ) (a : I)
    (F : ∀ i, Finset ((Q.labelMenu I r n).Answer i)) (s fuel : ℕ) :
    FitsSize F (Q.labelClock r n a s fuel) (2*fuel+1) := by
  induction fuel generalizing s with
  | zero => simpa [labelClock] using FitsSize.stop F (none : Option Q.Clock)
  | succ fuel ih =>
    by_cases h : s ≤ Q.K
    · obtain ⟨U,hU,hu⟩ := ih (s+1)
      let j : Q.Clock := ⟨s,Nat.lt_succ_of_le h⟩
      let t := Q.labelClock r n a s (fuel+1)
      refine ⟨insert t (insert (.stop (some j)) U),?_,?_⟩
      · have := Finset.card_insert_le t (insert (.stop (some j)) U)
        have := Finset.card_insert_le (.stop (some j)) U
        omega
      · simp only [t,labelClock,dite_eq_left h,FitsPool]
        refine ⟨Finset.mem_insert_self _ _,fun _ _ => ?_⟩
        split
        · simp [FitsPool,j]
        · exact hu.mono (by intro a ha; simp [ha])
    · rw [labelClock,dite_eq_right h]
      obtain ⟨U,hU,hu⟩ := FitsSize.stop F (none : Option Q.Clock)
      exact ⟨U, by omega, hu⟩

theorem beginLabel_size (r n : ℕ) (a : I)
    (F : ∀ i, Finset ((Q.labelMenu I r n).Answer i)) :
    FitsSize F (Q.beginLabel r n a) (2*(Q.K+1)+1) :=
  Q.labelClock_size r n a F 0 _

end PathPrinting.Forest.Search
