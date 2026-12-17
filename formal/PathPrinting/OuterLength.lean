module

public import PathPrinting.OuterPair
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open SimpleGraph Thin.Grid

def clipRank (n w : ℕ) := min w (n*n)
def labels (n : ℕ) := 2*Nat.clog 2 (n+1)
def confidence (n : ℕ) (a : ℝ) := (5+⌈a⌉₊)*(labels n+1)

variable {n w : ℕ} {G : SimpleGraph (Fin n)}

theorem clipped (h : Bounded G w) : Bounded G (clipRank n w) := by
  intro S hs
  have hr := h hs
  have hl : (inside G S).ncard ≤ n*n := by
    have ht := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin n))
    rw [Fintype.card_prod,Fintype.card_fin] at ht
    exact (Set.ncard_le_card (inside G S)).trans (by simpa only [Nat.card_eq_fintype_card] using ht)
  have hp : 0 < S.ncard := by
    let _ := hs.1.nonempty.to_subtype
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_pos
  unfold RankLE at hr ⊢
  unfold clipRank
  omega

theorem labels_le (n w : ℕ) : n ≤ 2^labels n ∧ clipRank n w+1 ≤ 2^labels n := by
  have hn := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
  have hl : (n+1)*(n+1) ≤ 2^labels n := by
    rw [labels,two_mul,pow_add]
    exact Nat.mul_le_mul hn hn
  unfold clipRank
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at hl
  omega

theorem confidence_le (n : ℕ) (a : ℝ) : 5*(labels n+1) ≤ confidence n a :=
  Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem confidence_error [NeZero n] (a : ℝ) :
    1/(2:ℝ)^confidence n a ≤ (n:ℝ)^(-a) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (NeZero.pos n)
  have hl : (n:ℝ) ≤ 2^labels n := by exact_mod_cast (labels_le n 0).1
  have he := Real.rpow_le_rpow_of_exponent_le hn (Nat.le_ceil a)
  rw [Real.rpow_natCast] at he
  rw [Real.rpow_neg (by positivity),← one_div]
  apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos (zero_lt_one.trans_le hn) _)
  refine (he.trans (pow_le_pow_left₀ (by positivity) hl _)).trans ?_
  rw [← pow_mul]
  refine pow_le_pow_right₀ (by norm_num) ?_
  rw [mul_comm,confidence]
  exact Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_succ _)

end PathPrinting.Blocks.Outer
