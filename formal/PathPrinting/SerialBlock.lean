module

public import PathPrinting.BitWave
public import PathPrinting.PolyBlock

@[expose] public section
noncomputable section
namespace PathPrinting.Comparison

open Slots Schedule
variable {I : Type} [Fintype I] {J r n C S : ℕ}

theorem serial_block [Nonempty I]
    (U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) (hu : ∀ v, ‖U v‖ = ‖v‖)
    (hn : 2 ≤ n) (hl : 20 ≤ Nat.clog 2 n) (hr : r ≤ Nat.clog 2 n)
    (hJ : 2 ≤ J) (hj : J ≤ 2^(C*Nat.clog 2 n))
    (hi : Fintype.card I ≤ 2^(S*Nat.clog 2 n)) :
    let u := Nat.clog 2 n
    let a := r*u
    let b := precisionBits J a
    let k := precisionStages J a
    let z := 1-1/(J:ℝ)
    ∃ (e : Ancillas b k × I ↪ (Fin ((r+2*C+S+3)*u) → Bool)) (d : Bits.Driver b k),
      d.Valid ⟨J,hJ,(precision_grid J a hJ 0).1⟩ ∧
      (∀ m x, zeroBlock U b k z x = takeZero e (d.unitary U hu m e (putZero e x))) ∧
      ‖zeroBlock U b k z - Geometric.inverseAverage z (complexOp U)‖ ≤ 1/(n:ℝ)^r ∧
      d.cost ≤ Bits.price b k ∧ Bits.space b ≤ 14*(2*((r+C+2)*u)+2) ∧
      steps J a < 2*(J*(a+2)) := by
  obtain ⟨e, he, herr, _, _, hsteps⟩ := polynomial_block U hu hn hl hr hJ hj hi
  let s : Bits.ClockIn (precisionBits J (r*Nat.clog 2 n)) :=
    ⟨J, hJ, (precision_grid J (r*Nat.clog 2 n) hJ 0).1⟩
  obtain ⟨p, hp⟩ := Bits.drivers (precisionBits J (r*Nat.clog 2 n))
    (precisionStages J (r*Nat.clog 2 n))
  obtain ⟨d, _, hd⟩ := hp s
  have hU : ‖U‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp [hu x]
  have hz := clock_z (J := (J:ℝ)) (by exact_mod_cast hJ)
  have hb := (poly_precision hl hr hj).2
  refine ⟨e, d, hd, ?_, ?_, hd.cost_le, ?_, hsteps⟩
  · intro m x
    rw [hd.unitary_eq U hu m e]
    exact he x
  · simpa only [idealBlock_eq U hU _ hz.1.le hz.2] using herr
  · unfold Bits.space Bits.width
    omega

end PathPrinting.Comparison
