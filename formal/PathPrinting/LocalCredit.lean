module

public import PathPrinting.BandWidth
public import PathPrinting.FirstReturn

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Confidence
variable {S : Type}

/-- A guard can finish the loop; a failed check or running out of
fuel rejects. The proof-only resistance and invariant are absent. -/
def retryJump (go : S → Bool) (step : S → PMF (Option S)) : ℕ → S → PMF (Option S)
  | 0, s => if go s then PMF.pure none else PMF.pure (some s)
  | m+1, s => if go s then
      (step s).bind fun
        | none => PMF.pure none
        | some t => retryJump go step m t
    else PMF.pure (some s)

def stopped (go : S → Bool) (good : S → Prop) (reject : Prop) : Option S → Prop
  | none => reject
  | some t => good t ∧ go t = false

def progress (r : S → ℝ) (good : S → Prop) (reject : Prop) (s : S) : Option S → Prop
  | none => reject
  | some t => good t ∧ 16*r t ≤ r s

/-- Every active step pays the local allowance A/r. Only a span at
least U pays the extra C/r. This avoids multiplying either by log n. -/
structure LocalShrinks (go : S → Bool) (step : S → PMF (Option S)) (r : S → ℝ)
    (good : S → Prop) (reject : Prop) (L U A C E : ℝ) : Prop where
  pos : 0 < L
  upper_pos : 0 < U
  scale : 0 ≤ A
  upper_scale : 0 ≤ C
  overhead : 0 ≤ E
  active : ∀ s, good s → go s = true → L ≤ r s
  bound : ∀ s, good s → go s = true →
    miss (step s) (progress r good reject s) ≤
      A*(1/r s)+(if U ≤ r s then C*(1/r s) else 0)+E

private theorem potential_amortized {go : S → Bool} {step : S → PMF (Option S)}
    {r : S → ℝ} {good : S → Prop} {reject : Prop} {L E : ℝ}
    (P D : S → ℝ) (hE : 0 ≤ E)
    (hP : ∀ s, 0 ≤ P s)
    (active : ∀ s, good s → go s = true → L ≤ r s)
    (bound : ∀ s, good s → go s = true →
      miss (step s) (progress r good reject s) ≤ D s + E)
    (remain : ∀ s, good s → go s = true → 0 ≤ P s - D s)
    (decrease : ∀ s t, good s → go s = true → 16*r t ≤ r s → P t ≤ P s - D s)
    (m : ℕ) (s : S) (hs : good s) (hr : r s < 16^m*L) :
    miss (retryJump go step m s) (stopped go good reject) ≤ P s + m*E := by
  have hp (n : ℕ) (t : S) : 0 ≤ P t + n*E :=
    add_nonneg (hP t) (mul_nonneg (Nat.cast_nonneg _) hE)
  induction m generalizing s with
  | zero =>
    have hg : go s = false := by
      cases h : go s with
      | false => rfl
      | true => exact ((not_le.mpr (by simpa using hr)) (active s hs h)).elim
    rw [retryJump, ite_eq_right (by simp [hg])]
    exact (miss_pure (show stopped go good reject (some s) from ⟨hs,hg⟩)).le.trans (hp _ _)
  | succ m ih =>
    rw [retryJump]
    split
    · rename_i hg
      have hrem : 0 ≤ P s - D s + m*E :=
        add_nonneg (remain s hs hg) (mul_nonneg (Nat.cast_nonneg _) hE)
      refine le_trans (miss_bind (bound s hs hg) hrem ?_) (by push_cast; linarith)
      rintro (_|t) ht
      · exact (miss_pure (show stopped go good reject none from ht)).le.trans hrem
      · obtain ⟨ht',hc⟩ := ht
        have hr' : r t < 16^m*L := by rw [pow_succ] at hr; linarith
        exact (ih t ht' hr').trans (add_le_add (decrease s t hs hg hc) le_rfl)
    · rename_i hg
      have hg' : go s = false := by simpa using hg
      exact (miss_pure (show stopped go good reject (some s) from ⟨hs,hg'⟩)).le.trans (hp _ _)

namespace LocalShrinks
variable {go : S → Bool} {step : S → PMF (Option S)} {r : S → ℝ}
  {good : S → Prop} {reject : Prop} {L U A C E : ℝ}

theorem amortized (h : LocalShrinks go step r good reject L U A C E)
    (m : ℕ) (s : S) (hs : good s) (hr : r s < 16^m*L) :
    miss (retryJump go step m s) (stopped go good reject) ≤
      A*credit L (r s) + C*credit U (r s) + m*E := by
  let P := fun s => A*credit L (r s) + C*credit U (r s)
  let D := fun s => A*(1/r s)+(if U ≤ r s then C*(1/r s) else 0)
  have dec (s : S) (t : ℝ) (hs : good s) (hg : go s = true) (ht : 16*t ≤ r s) :
      A*credit L t + C*credit U t ≤ P s - D s := by
    have hl := credit_step h.pos (h.active s hs hg) ht
    by_cases hu : U ≤ r s
    · have huc := credit_step h.upper_pos hu ht
      dsimp [P,D]; rw [ite_eq_left hu]
      nlinarith [mul_le_mul_of_nonneg_left hl h.scale,
        mul_le_mul_of_nonneg_left huc h.upper_scale]
    · have hzero : credit U t = 0 := by
        have : ¬ U ≤ t := by linarith [h.upper_pos]
        simp [credit, this]
      dsimp [P,D]; rw [ite_eq_right hu, hzero]
      have hc := mul_nonneg h.upper_scale (credit_bounds h.upper_pos (r s)).1
      nlinarith [mul_le_mul_of_nonneg_left hl h.scale]
  apply potential_amortized P D h.overhead _ h.active _ _ _ m s hs hr
  · intro t
    exact add_nonneg (mul_nonneg h.scale (credit_bounds h.pos _).1)
      (mul_nonneg h.upper_scale (credit_bounds h.upper_pos _).1)
  · intro t ht hg
    exact h.bound t ht hg
  · intro t ht hg
    have hd := dec t 0 ht hg (by linarith [h.active t ht hg, h.pos])
    have hp : 0 ≤ A*credit L 0 + C*credit U 0 :=
      add_nonneg (mul_nonneg h.scale (credit_bounds h.pos _).1)
        (mul_nonneg h.upper_scale (credit_bounds h.upper_pos _).1)
    linarith
  · intro t v ht hg hv
    exact dec t (r v) ht hg hv

theorem logarithmic (h : LocalShrinks go step r good reject L U A C E)
    (N : ℕ) (s : S) (hs : good s) (hr : r s ≤ N) (hl : 1 ≤ L) :
    let m := Nat.clog 2 (N+1)
    miss (retryJump go step m s) (stopped go good reject) ≤
      A*(16/(15*L)) + C*(16/(15*U)) + m*E := by
  intro m
  have he : N < 16^m := (Nat.lt_succ_self _).trans_le
    ((Nat.le_pow_clog (by decide : 1 < 2) (N+1)).trans (Nat.pow_le_pow_left (by decide) _))
  have ht : r s < 16^m*L := (hr.trans_lt (by exact_mod_cast he : (N:ℝ) < 16^m)).trans_le
    (le_mul_of_one_le_right (by positivity) hl)
  exact (h.amortized m s hs ht).trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (credit_bounds h.pos _).2 h.scale)
      (mul_le_mul_of_nonneg_left (credit_bounds h.upper_pos _).2 h.upper_scale)) le_rfl)
end LocalShrinks
end PathPrinting.Electrical
