module

public import PathPrinting.MaskBirth
public import PathPrinting.MaskDecay

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin
open Finset

variable {I Ω : Type} {l : ℕ}

def pending (f : I → ℕ) (j : ℕ) (s : Finset I) := s.filter (fun i => j ≤ f i)

theorem birth_ge (b : Ω → I → Bool) (w : Fin l → Ω) (i : I) (j : ℕ) (hj : j ≤ l) :
    j ≤ birth b w i ↔ ∀ k : Fin l, k.val < j → b (w k) i = false := by
  induction l generalizing j with
  | zero => simp [Nat.eq_zero_of_le_zero hj]
  | succ l ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [birth,Fin.forall_fin_succ]
      cases hb : b (w 0) i <;> simp [ih (Fin.tail w) j (by omega),Fin.tail]

theorem pending_update (b : Ω → I → Bool) (w : Fin l → Ω) (s : Finset I)
    (j : Fin l) (ω : Ω) :
    pending (birth b (Function.update w j ω)) j s = pending (birth b w) j s := by
  ext i
  simp only [pending,mem_filter,birth_ge _ _ _ _ j.isLt.le]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  rw [Function.update_of_ne (ne_of_lt (show k < j from hk))]

theorem pending_next (b : Ω → I → Bool) (w : Fin l → Ω) (s : Finset I) (j : Fin l) :
    (pending (birth b w) (j.val+1) s).card +
      (hits b (w j) (pending (birth b w) j s)).card = (pending (birth b w) j s).card := by
  have he : pending (birth b w) (j.val+1) s =
      (pending (birth b w) j s).filter (fun i => ¬ b (w j) i = true) := by
    ext i
    simp only [pending,mem_filter,birth_ge b w i _ j.isLt,birth_ge b w i _ j.isLt.le,
      Bool.not_eq_true]
    constructor
    · rintro ⟨hi,h⟩
      exact ⟨⟨hi,fun k hk => h k (by omega)⟩,h j (by omega)⟩
    · rintro ⟨⟨hi,h⟩,hj⟩
      refine ⟨hi,fun k hk => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with ht|ht
      · exact h k ht
      · exact (Fin.ext ht).symm ▸ hj
  rw [he,add_comm]
  exact card_filter_add_card_filter_not _

def Regular (f : I → ℕ) (r : ℝ) (A l : ℕ) (s : Finset I) : Prop :=
  ∀ j ≤ l, ((pending f j s).card:ℝ) ≤ A+2*r^j*s.card ∧
    r^j*s.card ≤ (A:ℝ)+2*(pending f j s).card

/-- A set entirely restored by the next step had few members
missing at this step. No conditioning on the chosen set is used. -/
theorem Regular.cleared {f : I → ℕ} {r : ℝ} {A j : ℕ} {s : Finset I}
    (h : Regular f r A l s) (hr : 1/2 ≤ r) (hj : j < l) (hs : ∀ i ∈ s, f i < j+1) :
    r^(j+1)*s.card ≤ (A:ℝ) ∧ (pending f j s).card ≤ 5*A := by
  have h0 : pending f (j+1) s = ∅ :=
    eq_empty_of_forall_notMem fun i hi => by
      obtain ⟨hi,hge⟩ := mem_filter.mp hi
      exact (hs i hi).not_ge hge
  have h₁ := (h (j+1) hj).2
  simp only [h0,card_empty,Nat.cast_zero,mul_zero,add_zero] at h₁
  refine ⟨h₁,?_⟩
  rw [pow_succ] at h₁
  have : 0 ≤ r := by linarith
  have h₂ := mul_le_mul_of_nonneg_right hr (show 0 ≤ r^j*s.card by positivity)
  exact_mod_cast (show ((pending f j s).card:ℝ) ≤ 5*A from by
    linarith [(h j hj.le).1])

end PathPrinting.Blocks.Thin
