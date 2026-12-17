module

public import PathPrinting.SerialBlock
public import PathPrinting.WireAmplitude

@[expose] public section
noncomputable section
namespace PathPrinting
open Slots Comparison
variable {b k W J r n C S : ℕ} {I : Type} [Fintype I]

namespace Bits

/-- Complex extension of the real gate sequence on an arbitrary slot
input with blank comparison and flag wires. The two components use
the very same gates and arithmetic, not two sequential calls. -/
def Driver.flash (d : Driver b k) (h : width b ≤ W)
    (U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) (m : Duo 7 W)
    (x : EuclideanSpace ℂ I) : EuclideanSpace ℂ (Ripple.Address b k I) :=
  let t := (d.wired h U m).2.2
  let part := fun f : ℂ → ℝ =>
    Ripple.flatten (t (Ripple.expand (input b k (WithLp.toLp 2 (fun i => f (x i))))))
  WithLp.toLp 2 (fun j => Complex.mk (part Complex.re j) (part Complex.im j))

theorem Driver.Valid.flash_eq {s : ClockIn b} {d : Driver b k} (hd : d.Valid s)
    (h : width b ≤ W) (U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)
    (m : Duo 7 W) (x : EuclideanSpace ℂ I) :
    takeZero (Ripple.embed b k I) (d.flash h U m x) =
      zeroBlock U b k (1-1/(s.val:ℝ)) x := by
  ext i
  let v := fun f : ℂ → ℝ => input b k (WithLp.toLp 2 (fun j => f (x j)))
  let j := Ripple.embed b k I (zeroAncillas b k,i)
  change Complex.mk (d.fire h U m (v Complex.re) j) (d.fire h U m (v Complex.im) j) =
    liftOperator (realBlock (1-1/(s.val:ℝ)) U b k) x i
  unfold j v
  rw [hd.fire_eq,hd.fire_eq,Ripple.inject_apply,Ripple.inject_apply,
    registerMap_input,registerMap_input]
  rfl

end Bits

namespace Comparison

/-- The two prices here are exact gate counts relative to a doubly
controlled walk primitive and a bound on the number of classical writes. -/
theorem wired_block [Nonempty I]
    (U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) (hu : ∀ v, ‖U v‖ = ‖v‖)
    (hn : 2 ≤ n) (hl : 20 ≤ Nat.clog 2 n) (hr : r ≤ Nat.clog 2 n)
    (hJ : 2 ≤ J) (hj : J ≤ 2^(C*Nat.clog 2 n))
    (hi : Fintype.card I ≤ 2^(S*Nat.clog 2 n)) :
    let u := Nat.clog 2 n
    let a := r*u
    let b := precisionBits J a
    let k := precisionStages J a
    let z := 1-1/(J:ℝ)
    ∃ d : Bits.Driver b k, d.Valid ⟨J,hJ,(precision_grid J a hJ 0).1⟩ ∧
      (∀ m x, takeZero (Ripple.embed b k I) (d.flash le_rfl U m x) = zeroBlock U b k z x) ∧
      ‖zeroBlock U b k z - Geometric.inverseAverage z (complexOp U)‖ ≤ 1/(n:ℝ)^r ∧
      Fintype.card (Ripple.Address b k I) ≤ 2^((2*r+4*C+S+7)*u) ∧
      (∀ m, (d.wired le_rfl U m).2.1 = Ripple.total b k d.cost) ∧
      d.cost ≤ Bits.price b k ∧ Bits.space b ≤ 14*(2*((r+C+2)*u)+2) ∧
      (Ripple.total b k d.cost).turns < 2*(J*(a+2)) := by
  obtain ⟨_,d,hd,_,herr,hcost,hspace,hsteps⟩ := serial_block U hu hn hl hr hJ hj hi
  refine ⟨d,hd,hd.flash_eq le_rfl U,herr,?_,fun m => (d.wired_cost le_rfl U m).2,
    hcost,hspace,?_⟩
  · obtain ⟨hk,hb⟩ := poly_precision hl hr hj
    rw [Ripple.address_card]
    apply (Nat.mul_le_mul_left _ hi).trans
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    simp only [Ripple.bits,add_mul,one_mul,Nat.mul_assoc] at hk hb ⊢
    omega
  · rw [Schedule.steps,walk_steps] at hsteps
    exact hsteps

end Comparison
end PathPrinting
