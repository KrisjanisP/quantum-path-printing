module

public import PathPrinting.CutScales

@[expose] public section
namespace PathPrinting.Forest

/-- The paper's N is two to this power. -/
def baseLog (n : ℕ) := Nat.clog 2 (Nat.clog 2 (2*n))

lemma four_le (ℓ : ℕ) (h : 4 ≤ ℓ) : ℓ+1 ≤ 2^(ℓ-1) := by
  induction ℓ, h using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k+1-1 = (k-1)+1 by omega, pow_succ]
    omega

theorem baseLog_spec (n : ℕ) (h : 4 ≤ Nat.clog 2 n) :
    0 < baseLog n ∧ Nat.clog 2 n ≤ 2^baseLog n ∧ 2^baseLog n ≤ n := by
  have hm := Nat.clog_mono_right 2 (show n ≤ 2*n by omega)
  have hu : Nat.clog 2 (2*n) ≤ Nat.clog 2 n + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
  have hlt : 2^(Nat.clog 2 n-1) < n := Nat.pow_lt_of_lt_clog (by omega)
  exact ⟨Nat.clog_pos (by decide) (by omega), hm.trans (Nat.le_pow_clog (by decide) _),
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.clog_le_of_le_pow (hu.trans (four_le _ h)))).trans hlt.le⟩

lemma start_bound (n T L : ℕ) (hn : 7 ≤ Nat.clog 2 n)
    (ht : T ≤ 8*n) (hl : L ≤ (Nat.clog 2 n)^2) :
    Nat.clog 2 (16*L*T) ≤ 4 * Nat.clog 2 n := by
  let ℓ := Nat.clog 2 n
  have hh : ℓ ≤ 2^ℓ := (Nat.lt_two_pow_self).le
  have hn' : 7 ≤ ℓ := hn
  apply Nat.clog_le_of_le_pow
  calc
    _ ≤ 16 * (2^ℓ)^2 * (8*2^ℓ) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 (hl.trans (Nat.pow_le_pow_left hh 2)))
        (ht.trans (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)))
    _ = 2^(7+3*ℓ) := by rw [pow_add,pow_mul']; ring
    _ ≤ 2^(4*ℓ) := Nat.pow_le_pow_right (by decide) (by omega)

lemma depth_guard (ℓ b N : ℕ) (hℓ : 4 ≤ ℓ) (hb : b ≤ 4*ℓ) (hn : ℓ ≤ N) :
    2*b ≤ N^3 := by
  have h : 8 ≤ N^2 := by nlinarith
  rw [pow_succ]
  exact le_trans (by omega : 2*b ≤ 8*N) (Nat.mul_le_mul_right _ h)

end PathPrinting.Forest
