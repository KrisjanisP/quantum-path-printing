module

public import PathPrinting.OuterEntries

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Kruskal Electrical SimpleGraph Locality Balls Paid Inspection Portal Thin.Grid

variable {n w b K : ℕ} {M : ℝ}

theorem deadline_le (hw : w+1 ≤ 2^b) (hk : K ≤ 2^b) (hm : M ≤ (2:ℝ)^b) :
    deadline w b K M + 1 ≤ 2^(3200*bits b) := by
  have hl : Real.sqrt (K*M) ≤ (2:ℝ)^b := by
    rw [Real.sqrt_le_iff]
    rw [pow_two]
    have hk' : (K:ℝ) ≤ 2^b := by exact_mod_cast hk
    exact ⟨by positivity,(mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg K)).trans
      (mul_le_mul_of_nonneg_right hk' (by positivity))⟩
  have hx : (base w b:ℝ) ≤ 2^(3*bits b) := by exact_mod_cast base_le hw
  have ha : deadline w b K M ≤ 2^(3*bits b*1024+b) := by
    apply Nat.ceil_le.mpr
    push_cast
    rw [pow_add,pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hx _) hl (by positivity) (by positivity)
  have ht := Nat.one_le_pow (3*bits b*1024+b) 2 (by decide)
  apply le_trans _ (Nat.pow_le_pow_right (by decide)
    (by unfold bits; omega : 3*bits b*1024+b+1 ≤ 3200*bits b))
  rw [pow_succ]
  omega

theorem fuel_le (w b : ℕ) : fuel w b+1 ≤ 2^(60*(w+1)*bits b) := by
  have hh : 40 ≤ bits b := by unfold bits; omega
  have ht : 5 ≤ slice b := (show 5 ≤ 2^3 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega : 3 ≤ 50*bits b))
  have hs : slice b+5 ≤ 2^(50*bits b+1) := by
    rw [pow_succ,← slice]
    omega
  have hf := (duration_le (slice b) (levels w b)).trans (Nat.mul_le_mul_left _ hs)
  rw [← pow_add] at hf
  have hl : levels w b+1+(50*bits b+1)+1 ≤ 60*(w+1)*bits b := by
    unfold levels bits
    ring_nf
    omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) hl)
  have hu := Nat.one_le_pow (levels w b+1+(50*bits b+1)) 2 (by decide)
  rw [pow_succ]
  unfold fuel
  omega

variable [NeZero n] (z : Menu n w b) (d : Fin n → ℕ) (G : SimpleGraph (Fin n))

/-- At the boundary between two writer ticks, count the live stack
and stage with both remaining counters. The stream is an observation. -/
abbrev Saved (K : ℕ) (M : ℝ) :=
  {t // Live z (equipment n w b) d G t} × Fin (fuel w b+1) × Fin (deadline w b K M+1)

theorem Menu.saved (hn : n ≤ 2^b) (hw : w+1 ≤ 2^b) (hk : K ≤ n) (hm : M ≤ (2:ℝ)^b) :
    Finite (Saved z d G K M) ∧ Nat.card (Saved z d G K M) ≤ 2^(2500*(w+1)*bits b^2) := by
  obtain ⟨hf,hs⟩ := z.live d G hn hw
  let _ := hf
  refine ⟨inferInstance,?_⟩
  rw [Saved,Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_fin]
  refine (Nat.mul_le_mul hs (Nat.mul_le_mul (fuel_le w b)
    (deadline_le hw (hk.trans hn) hm))).trans ?_
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold bits
  ring_nf
  omega

end PathPrinting.Blocks.Outer
