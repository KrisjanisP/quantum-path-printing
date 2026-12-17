module

public import PathPrinting.ScanBits

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Schedule

variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : Search G}
  {δ : ℝ} {r L u : ℕ}

/-- Every reply has a bounded scan price, whether or not the scan can return it. -/
theorem ScanWindow.answerPrice_le (h : Q.ScanWindow δ r L u)
    (o : Option (Q.Clock × Option (V × V))) :
    Q.answerPrice (Q.scanTrials δ) (Q.freshDraws δ) o ≤ 2^(400*u) := by
  let z := 2^u
  let n := Q.scanTrials δ
  let k := Q.freshDraws δ
  have hz : 1048576 ≤ z := by
    simpa [z] using Nat.pow_le_pow_right (show 0 < 2 by decide) h.large
  have hz' : 2 ≤ z := by omega
  have huz : u ≤ z := (Nat.lt_two_pow_self (n := u)).le
  have hn : Room z n 5 := by
    refine ⟨hz', h.trials.trans ?_⟩
    rw [sampleBound, show 5 = 3+2 by decide, pow_add]
    exact Nat.mul_le_mul
      ((show 10^13 ≤ (1048576:ℕ)^3 by decide).trans (Nat.pow_le_pow_left hz _))
      (Nat.pow_le_pow_left huz _)
  have hk : Room z k 3 := by
    refine ⟨hz', h.draws.trans ?_⟩
    rw [show 3 = 1+2 by decide, pow_add, pow_one]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left huz _)
  have hb : Room z (Q.b+2) 2 := ⟨hz', by nlinarith [h.levels]⟩
  have hs : Room z (rounds V) 2 := ⟨hz', by nlinarith [h.splits]⟩
  have h2 : Room z 2 1 := ⟨hz', by simpa⟩
  have h5 : Room z 5 1 := ⟨hz', by simpa using (show 5 ≤ z by omega)⟩
  have h156 : Room z 156 1 := ⟨hz', by simpa using (show 156 ≤ z by omega)⟩
  have h38912 : Room z 38912 1 := ⟨hz', by simpa using (show 38912 ≤ z by omega)⟩
  have hf : Room z (Q.followTests k) 8 := by
    exact (h2.mul hs).add (hs.mul (hb.add (hk.mul h5)))
  have hc : Room z (Q.coefficient n k) 16 := by
    exact (h156.mul hn).add (((hn.mul hf).add (hs.mul hk)).mul h38912)
  have ht : Room z (tick Q.K) 31 := by
    refine ⟨hz', ?_⟩
    rw [tick, show z^31 = 2^(u*31) from (pow_mul 2 u 31).symm]
    exact Nat.pow_le_pow_right (by decide) (by have := h.clocks; have := h.large; omega)
  have hcap : Q.coefficient n k * tick Q.K ≤ 2^(400*u) :=
    ((hc.mul ht).relax (by decide)).bits
  refine le_trans ?_ hcap
  cases o with
  | none =>
    change prefixCost n (Q.K+1) ≤ Q.coefficient n k * tick Q.K
    have hp : prefixCost n (Q.K+1) ≤ Q.powers n k (Fin.last Q.K) :=
      Nat.le_add_right _ _
    exact hp.trans (Q.powers_le n k _)
  | some a =>
    change Q.powers n k a.1 ≤ Q.coefficient n k * tick Q.K
    apply (Q.powers_le n k a.1).trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.succ_le_succ (Nat.le_of_lt_succ a.1.isLt)))

end PathPrinting.Forest.Search
