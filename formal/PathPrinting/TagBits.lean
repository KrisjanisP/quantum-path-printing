module

public import PathPrinting.Tag
public import PathPrinting.CutBase

@[expose] public section

namespace PathPrinting.Forest.Direction

def metaBits (r L : ℕ) := 2*Nat.clog 2 (r+1) + Nat.clog 2 L

theorem meta_fits {r L : ℕ} (c : Code r L) (hk : c.index < 2^r) :
    c.index.size < 2^Nat.clog 2 (r+1) ∧
      c.exponent.val < 2^Nat.clog 2 (r+1) ∧
      c.pos.val < 2^Nat.clog 2 L := by
  have hr := Nat.le_pow_clog (by decide : 1 < 2) (r+1)
  have hL := Nat.le_pow_clog (by decide : 1 < 2) L
  exact ⟨lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.size_le.mpr hk)) hr,
    lt_of_lt_of_le c.exponent.isLt hr, lt_of_lt_of_le c.pos.isLt hL⟩

theorem meta_bound (n a : ℕ) (hn : a+17 ≤ Nat.clog 2 n) :
    metaBits (width n) (SeedWalk.trials (confidence n a)) ≤ 4*baseLog n + 31 := by
  let ℓ := Nat.clog 2 n
  let b := baseLog n
  have hℓ : ℓ ≤ 2^b := (baseLog_spec n (by omega)).2.1
  have ha : a+8 ≤ ℓ := by dsimp [ℓ] at *; omega
  have hp : 0 < 2^b := by positivity
  have hw : width n + 1 ≤ 2^(4+b) := by
    rw [pow_add]
    dsimp [width, ℓ] at *
    nlinarith
  have ht : SeedWalk.trials (confidence n a) ≤ 2^(23+2*b) := by
    have hc : confidence n a ≤ (2^b)^2 := by
      unfold confidence
      change (a+8)*ℓ ≤ _
      exact (Nat.mul_le_mul ha (le_refl ℓ)).trans (by
        simpa [pow_two] using Nat.mul_le_mul hℓ hℓ)
    rw [pow_add, Nat.mul_comm 2 b, pow_mul]
    unfold SeedWalk.trials
    have hsq : 1 ≤ (2^b)^2 := by
      have h : 0 < (2^b)^2 := by positivity
      omega
    nlinarith
  have hwlog : Nat.clog 2 (width n + 1) ≤ 4+b := Nat.clog_le_of_le_pow hw
  have htlog : Nat.clog 2 (SeedWalk.trials (confidence n a)) ≤ 23+2*b :=
    Nat.clog_le_of_le_pow ht
  dsimp [metaBits]
  omega

end PathPrinting.Forest.Direction
