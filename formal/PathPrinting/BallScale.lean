module

public import PathPrinting.BallScore
public import PathPrinting.Paid

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph GraphFlow Paid

def seek (read : ℕ → Paid ℝ) : ℕ → ℕ → Paid ℕ
  | 0, j => ret j
  | n+1, j => (read j).seq fun a =>
      if 1/2 ≤ a then ret j else seek read n (j+1)

theorem seek_spec {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
    {r ε τ δ : ℝ} {read : ℕ → Paid ℝ} {L : ℕ}
    (hr : IsResistance G x y r) (he : ε < 1/24) (ht : 0 ≤ τ) (hd : 0 ≤ δ)
    (hcap : 2*max 1 r ≤ (2:ℝ)^L)
    (hp : ∀ j : ℕ, (2:ℝ)^j ≤ 4*max 1 r →
      Meets (read j) (Accurate G x y ((2:ℝ)^j) ε) τ δ) :
    Meets (seek read (L+1) 0)
      (fun j => max 1 r/2 ≤ (2:ℝ)^j ∧ (2:ℝ)^j ≤ 4*max 1 r)
      (((L:ℝ)+1)*τ) (((L:ℝ)+1)*δ) := by
  have aux : ∀ n j : ℕ, j+n = L+1 → j ≤ L →
      (2:ℝ)^j ≤ 4*max 1 r →
      Meets (seek read n j)
        (fun k => max 1 r/2 ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ 4*max 1 r)
        ((n:ℝ)*τ) ((n:ℝ)*δ) := by
    intro n
    induction n with
    | zero =>
        intro j hj hjL hb
        omega
    | succ n ih =>
        intro j hj hjL hb
        have hδ : 0 ≤ (n:ℝ)*δ := mul_nonneg (Nat.cast_nonneg _) hd
        have ht' : 0 ≤ (n:ℝ)*τ := mul_nonneg (Nat.cast_nonneg _) ht
        have hseq := (hp j hb).seq hδ (s := (n:ℝ)*τ)
          (R := fun k => max 1 r/2 ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ 4*max 1 r)
          (f := fun a => if 1/2 ≤ a then ret j else seek read n (j+1)) (by
            intro a ha
            have hpos : 0 < (2:ℝ)^j + r := add_pos (by positivity) hr.1
            have hacc := abs_le.mp (ha.1 r hr)
            by_cases hac : 1/2 ≤ a
            · have hsig : (1:ℝ)/3 ≤ (2:ℝ)^j / ((2:ℝ)^j+r) := by linarith
              have hratio := (le_div_iff₀ hpos).mp hsig
              have hone : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
              have hlow : max 1 r / 2 ≤ (2:ℝ)^j := by
                have : max 1 r ≤ 2*(2:ℝ)^j := max_le (by linarith) (by linarith)
                linarith
              rw [ite_eq_left hac]
              exact ret_meets (P := fun k => max 1 r/2 ≤ (2:ℝ)^k ∧
                (2:ℝ)^k ≤ 4*max 1 r) ⟨hlow,hb⟩ ht' hδ
            · have hnot : (2:ℝ)^j < 2*r := by
                by_contra! h
                have hsig : (2:ℝ)/3 ≤ (2:ℝ)^j / ((2:ℝ)^j+r) := by
                  apply (le_div_iff₀ hpos).2
                  linarith
                linarith [hacc.1]
              have hjlt : j < L := by
                by_contra! hn
                have heq : j = L := Nat.le_antisymm hjL hn
                subst j
                linarith [le_max_right (1:ℝ) r]
              have hb' : (2:ℝ)^(j+1) ≤ 4*max 1 r := by
                rw [pow_succ]
                linarith [le_max_right (1:ℝ) r]
              rw [ite_eq_right hac]
              exact ih (j+1) (by omega) (by omega) hb')
        simpa [seek, Nat.cast_succ, add_mul, one_mul, add_comm] using hseq
  have hb : (2:ℝ)^0 ≤ 4*max 1 r := by
    simp only [pow_zero]
    linarith [le_max_left (1:ℝ) r]
  simpa using aux (L+1) 0 (by omega) (by omega) hb

end PathPrinting.Balls
