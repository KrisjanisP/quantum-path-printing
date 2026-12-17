module

public import PathPrinting.TreeCharge
public import PathPrinting.PayRow

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks
open Paid Confidence

def retryNone {α : Type} (p : Paid (Option α)) : ℕ → Paid (Option α)
  | 0 => ret none
  | n+1 => p.seq fun a => if a.isSome then ret a else retryNone p n

theorem retryNone_bound {α : Type} {p : Paid (Option α)} {C : ℕ}
    (h : Bound p C) (n : ℕ) : Bound (retryNone p n) (n*C) := by
  induction n with
  | zero => exact ret_bound _ _
  | succ n ih =>
    rw [retryNone,Nat.succ_mul,add_comm (n*C)]
    apply h.seq
    rintro (_|a)
    · exact ih
    · exact ret_bound _ _

theorem retryNone_builds {α : Type} {p : Paid (Option α)} {Q : Pricing}
    (h : Builds Q p) (n : ℕ) : Builds Q (retryNone p n) := by
  induction n with
  | zero => exact Builds.ret _ _
  | succ n ih =>
    rw [retryNone]
    apply h.seq
    rintro (_|a)
    · exact ih
    · exact Builds.ret _ _

private theorem retryNone_sound {α : Type} {P : α → Prop} {p : Paid (Option α)}
    {A δ : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ δ) (hs : Meets p (Trial False P) A δ)
    (n : ℕ) : Meets (retryNone p n) (Trial False P) (n*A) (n*δ) := by
  induction n with
  | zero => exact ret_meets (by simp [Trial]) (by positivity) (by positivity)
  | succ n ih =>
    rw [retryNone,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,add_comm _ A,add_comm _ δ]
    apply hs.seq (by positivity)
    rintro (_|a) h
    · exact ih
    · exact ret_meets h (by positivity) (by positivity)

private theorem retryNone_empty {α : Type} (p : Paid (Option α)) (n : ℕ) :
    miss (retryNone p n) (fun y => y.1 ≠ none) = (miss p (fun y => y.1 ≠ none))^n := by
  classical
  let E : Set (Option α × ℕ) := {y | y.1 = none}
  simp only [miss,not_not]
  change ((retryNone p n).toOuterMeasure E).toReal = (p.toOuterMeasure E).toReal ^ n
  induction n with
  | zero => simp [retryNone,Paid.ret,PMF.toOuterMeasure_pure_apply,E]
  | succ n ih =>
    have hmul : (retryNone p (n+1)).toOuterMeasure E =
        p.toOuterMeasure E * (retryNone p n).toOuterMeasure E := by
      rw [retryNone,Paid.seq,PMF.toOuterMeasure_bind_apply]
      trans ∑' a, E.indicator p a * (retryNone p n).toOuterMeasure E
      · apply tsum_congr
        rintro ⟨(_|a),k⟩
        · rw [PMF.toOuterMeasure_map_apply,Set.indicator_of_mem (by simp [E])]
          rfl
        · simp [PMF.toOuterMeasure_map_apply,Paid.ret,PMF.toOuterMeasure_pure_apply,E]
      · rw [ENNReal.tsum_mul_right,← PMF.toOuterMeasure_apply]
    rw [hmul,ENNReal.toReal_mul,ih,pow_succ']

theorem retryNone_meets {α : Type} {P : α → Prop} {p : Paid (Option α)} {A δ ρ : ℝ}
    (ha : 0 ≤ A) (hd : 0 ≤ δ) (hr : 0 ≤ ρ) (hs : Meets p (Trial False P) A δ)
    (hl : Meets p (Trial True P) A ρ) (n : ℕ) :
    Meets (retryNone p n) (Trial True P) (n*A) (n*δ+ρ^n) := by
  have hp : miss p (fun y => y.1 ≠ none) ≤ ρ := by
    refine (miss_mono ?_).trans hl
    rintro ⟨(_|a),k⟩ h
    · exact False.elim (h.1 trivial)
    · simp
  have he : miss (retryNone p n) (fun y => y.1 ≠ none) ≤ ρ^n := by
    rw [retryNone_empty]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ']
      exact mul_le_mul hp ih (pow_nonneg (miss_nonneg _ _) _) hr
  let r := retryNone p n
  let U : Set (Option α × ℕ) := {y | ¬ (Trial False P y.1 ∧ (y.2:ℝ) ≤ n*A)}
  let E : Set (Option α × ℕ) := {y | ¬ y.1 ≠ none}
  have hsub : {y : Option α × ℕ | ¬ (Trial True P y.1 ∧ (y.2:ℝ) ≤ n*A)} ⊆ U ∪ E := by
    rintro ⟨(_|a),k⟩ h
    · exact Or.inr (by simp [E])
    · exact Or.inl h
  exact ((chance_mono (p := r) hsub).trans (chance_union r U E)).trans
    (add_le_add (retryNone_sound ha hd hs n) he)

end PathPrinting.Blocks
