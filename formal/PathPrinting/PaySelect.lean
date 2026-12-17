module

public import PathPrinting.PayClock
public import PathPrinting.PayStage
public import PathPrinting.PayTrial

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Kit
open SimpleGraph Paid Dial

/-- In addition to ordinary probes, one sample row and its repeated
tests, plus both admission rows. There is no recursive term here. -/
def units (A : Kit) := lightUnits (A.b.K+1) A.b + (A.b.count+A.b.count)

theorem units_le (A : Kit) {j : ℕ} (hj : j ≤ A.b.K) :
    lightUnits (j+1) (A.batch j) + (A.b.count+A.b.count) ≤ A.units := by
  simp only [units,batch,lightUnits,examUnits,testUnits,surveyUnits,jumpUnits]
  gcongr

variable {V I S : Type} [DecidableEq V] [Fintype V] {G D : SimpleGraph V}
  {k : ℕ}

/-- The measured preparation pays for the locally unpriced draws and
bracket tests on every history. Each dry attempt pays from its own
scaled invoice, without another multiplication of the scale. -/
theorem online_code (A : Kit) (hd : D ≤ G) (hp : 0 < A.P.shots) (hk : A.units ≤ k)
    (c : V → ℕ) (x y : V) (R : Rules) (read : Fetch V I) (r : Runner V I S)
    (grant : A.Setting → Paid ℕ)
    (hg : ∀ z, Builds (Shot G c) (grant z))
    (hr : ∀ m e f j, Subsidy (Shot G c) (k+1) 0 (r.attempt D read x y A.b.n m e f j)) :
    Subsidy (Shot G c) (k+1) 0 (A.online G D c x y R read r grant) := by
  rw [online,assess,seq_assoc]
  apply Subsidy.absorb (A.prepare_code G c x y)
  intro z hz
  obtain ⟨hj,ht⟩ := A.prepare_debit G c x y hz
  let C := A.dial c z.1.1 z.1.2
  let b := A.batch z.1.1
  have hsum : lightUnits C.K b*C.stride + (b.count+b.count)*C.stride ≤ k*z.2 := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul ((A.units_le hj).trans hk) ht
  apply Subsidy.mono _ hsum
  rw [seq_send]
  apply (C.light_code hd hp (Nat.succ_pos k) x y R b).seq
  rintro (_|a)
  · exact (Subsidy.paid (hg z.1) (Nat.succ_pos k)).prepend fun m =>
      C.choice_code hd hp (Nat.succ_pos k) x y R b _ (hr m)
  · exact Subsidy.ret _ _ _ _

end PathPrinting.Electrical.Kit
