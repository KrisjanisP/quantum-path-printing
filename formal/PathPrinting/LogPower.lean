module

public import PathPrinting.StackWidths

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open Direction

theorem log_power (n a M : ℕ) (hn : a+17 ≤ Nat.clog 2 n)
    (hw : M ≤ 2*n^2) :
    let N := 2^baseLog n
    N ≤ 4*Nat.clog 2 n ∧ SeedWalk.trials (confidence n a) ≤ 4000001*N^2 ∧
      Nat.log 2 (Nat.log 2 M) ≤ 3*N := by
  let ℓ := Nat.clog 2 n
  let j := baseLog n
  let N := 2^j
  have hℓ : 17 ≤ ℓ := by omega
  obtain ⟨hj, hmin, _⟩ := baseLog_spec n (by omega)
  change ℓ ≤ N at hmin
  have hclog : Nat.clog 2 (2*n) ≤ ℓ+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
  have hpred : 2^(j-1) < Nat.clog 2 (2*n) := by
    apply Nat.pow_lt_of_lt_clog
    change j-1 < j
    omega
  have hN : N ≤ 4*ℓ := by
    have hp : N = 2^(j-1)*2 := by
      dsimp [N]
      rw [← pow_succ]
      congr 1
      omega
    rw [hp]
    omega
  have htrials : SeedWalk.trials (confidence n a) ≤ 4000001*N^2 := by
    have ha : a+8 ≤ N := by omega
    have hb : (a+8)*ℓ ≤ N^2 := by
      calc
        _ ≤ N*N := Nat.mul_le_mul ha hmin
        _ = N^2 := by ring
    have hp : 0 < N^2 := by dsimp [N]; positivity
    unfold SeedWalk.trials confidence
    nlinarith
  have hnsize : n ≤ 2^ℓ := Nat.le_pow_clog (by decide) n
  have hbound : M ≤ 2^(1+2*ℓ) := by
    calc
      M ≤ 2*n^2 := hw
      _ ≤ 2*(2^ℓ)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnsize 2)
      _ = 2^(1+2*ℓ) := by rw [Nat.mul_comm 2 ℓ, pow_add, pow_mul]; ring
  have hlog : Nat.log 2 M ≤ 1+2*ℓ := by
    simpa only [Nat.log_pow (by decide : 1 < 2)] using
      (Nat.log_mono_right hbound : Nat.log 2 M ≤ Nat.log 2 (2^(1+2*ℓ)))
  have hloglog : Nat.log 2 (Nat.log 2 M) ≤ 3*N := by
    have := Nat.log_le_self 2 (Nat.log 2 M)
    omega
  exact ⟨hN, htrials, hloglog⟩

end PathPrinting.Forest
