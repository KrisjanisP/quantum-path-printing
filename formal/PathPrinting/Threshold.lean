module

public import PathPrinting.BucketGrid

@[expose] public section

namespace PathPrinting.Hash

variable {r : ℕ}

noncomputable def threshold (rank : Bits r ≃ Fin (2^r)) (h : ℕ) :=
  Finset.univ.filter fun v => (rank v).val < 2^r / h

theorem threshold_rate (rank : Bits r ≃ Fin (2^r)) (h : ℕ) (hd : h ∣ 2^r) :
    hitRate (threshold rank h) = 1 / (h:ℝ) := by
  classical
  have hc : (threshold rank h).card = 2^r / h := by
    simpa [threshold, gridEligible] using
      (gridEligible_card Finset.univ (fun _ => 1) rank (2^r / h) 0
        (Finset.mem_univ _) (by simpa using Nat.div_le_self (2^r) h))
  have hh : h ≠ 0 := by
    intro hz
    subst h
    simp at hd
  have hm : (2^r / h) * h = 2^r := Nat.div_mul_cancel hd
  have hmr : (((2^r / h : ℕ) : ℝ) * (h : ℝ)) = (2:ℝ)^r := by
    exact_mod_cast hm
  have hhreal : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  have hp : (2:ℝ)^r ≠ 0 := by positivity
  rw [hitRate, hc]
  field_simp
  nlinarith

theorem threshold_one (rank : Bits r ≃ Fin (2^r)) :
    threshold rank 1 = Finset.univ := by
  classical
  ext v
  simp [threshold]

end PathPrinting.Hash
