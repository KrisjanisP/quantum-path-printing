module

public import PathPrinting.Paid
public import PathPrinting.Decay

@[expose] public section
noncomputable section
namespace PathPrinting.Grover
open Confidence Paid

variable {A : Type} {p q : PMF (Option A)} {P : A → Prop}

/-- Every attempt verifies its reply. Retrying after a miss uses a fresh draw. -/
def next (p q : PMF (Option A)) : PMF (Option A) :=
  p.bind fun a => match a with
    | none => q
    | some i => PMF.pure (some i)

def Sound (p : PMF (Option A)) (P : A → Prop) : Prop :=
  ∀ i, some i ∈ p.support → P i

theorem Sound.next (hp : Sound p P) (hq : Sound q P) :
    Sound (Grover.next p q) P := by
  intro i hi
  obtain ⟨a,ha,hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hi
  cases a with
  | none => exact hq _ hs
  | some a =>
    have : i = a := by simpa using hs
    exact this.symm ▸ hp _ ha

theorem next_none (p q : PMF (Option A)) :
    (next p q none).toReal = (p none).toReal * (q none).toReal := by
  classical
  rw [next, PMF.bind_apply, tsum_eq_single none]
  · simp
  · rintro (_|i) h
    · contradiction
    · simp

def retry (p : PMF (Option A)) : ℕ → PMF (Option A)
  | 0 => PMF.pure none
  | r+1 => next p (retry p r)

theorem Sound.retry (hp : Sound p P) (r : ℕ) : Sound (Grover.retry p r) P := by
  induction r with
  | zero => simp [Grover.retry, Sound]
  | succ r ih => exact hp.next ih

theorem retry_none (p : PMF (Option A)) (r : ℕ) :
    (retry p r none).toReal = (p none).toReal ^ r := by
  induction r with
  | zero => simp [retry]
  | succ r ih => rw [retry, next_none, ih, pow_succ']

def Answer (P : A → Prop) : Option A → Prop
  | none => ¬ ∃ i, P i
  | some i => P i

def reserve (p : PMF A) (cost : ℕ) : Paid A := p.map (fun x => (x,cost))

theorem reserve_bound (p : PMF A) (cost : ℕ) : Bound (reserve p cost) cost := by
  intro y hy
  obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  exact le_rfl

theorem Sound.reserve_meets (hp : Sound p P) {δ : ℝ} (hd : 0 ≤ δ)
    (he : (∃ i, P i) → (p none).toReal ≤ δ) (cost : ℕ) :
    Meets (reserve p cost) (Answer P) cost δ := by
  unfold reserve Meets miss
  rw [PMF.toOuterMeasure_map_apply]
  change (p.toOuterMeasure {a | ¬ (Answer P a ∧ (cost:ℝ) ≤ cost)}).toReal ≤ δ
  by_cases h : ∃ i, P i
  · have hm : p.toOuterMeasure {a | ¬ (Answer P a ∧ (cost:ℝ) ≤ cost)} =
        p.toOuterMeasure {none} := by
      apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
      ext a
      cases a with
      | none => simp [Answer,h]
      | some i =>
        by_cases hi : some i ∈ p.support
        · simp [Answer,hp _ hi]
        · simp [hi]
    rw [hm, PMF.toOuterMeasure_apply_singleton]
    exact he h
  · have hm : p.toOuterMeasure {a | ¬ (Answer P a ∧ (cost:ℝ) ≤ cost)} =
        p.toOuterMeasure ∅ := by
      apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
      ext a
      cases a with
      | none => simp [Answer,h]
      | some i =>
        by_cases hi : some i ∈ p.support
        · simp [Answer,hp _ hi]
        · simp [hi]
    rw [hm]
    simpa using hd

end PathPrinting.Grover
