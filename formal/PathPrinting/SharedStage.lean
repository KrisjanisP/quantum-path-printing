module

public import PathPrinting.SharedRace
public import PathPrinting.SharedLeaf
public import PathPrinting.RaceChoice

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Paid SimpleGraph

variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {d k : ℕ}
  {x y : V} (S : Socket G I)

namespace Dial

/-- Calibration plus one fresh row. Every pair of dry invocations gets
two parent units, even if a child has cap zero. Unused units are slack. -/
def choiceCost (C : Dial V) (b : Batch) := b.count*C.stride + b.count*(C.stride+2)

def choiceJob [DecidableEq V] {w : Bounds} (C : Dial V) (v : Reserve w G D C.P) (hp : 0 < C.P.shots)
    (hk : 0 < k) (hne : x ≠ y) (R : Rules) (b : Batch) (hb : 4+b.K ≤ 5*w.N)
    (L : ℕ) {call : Backup D} (hf : FitsCall b.n call)
    (r : Fin (C.P.shots+1) → Fin b.count → Race.Child (stock S C.c w) d k b.n I call)
    (keys : Board.Control R) :
    Job (stock S C.c w) d k (C.choiceCost b) (C.portChoice D x y R b S.feed L call) := by
  unfold portChoice choiceCost
  apply (C.cutJob S v hp hk hne R b (by omega) keys).seq
  rintro ⟨_|z,t⟩
  · exact Job.pure _
  · let cutoff := Board.clip C.P.shots z
    let t := (C.entryJob (d := d) S v hp hk hne R b hb L cutoff.val keys).same
      (C.portEntry_clip D x y R b S.feed L z)
    exact (Race.storedJob hf (r cutoff) t).map _

end Dial

namespace Kit
open Dial

def localCost (A : Kit) (c : V → ℕ) (z : A.Setting) :=
  let C := A.dial c z.1 z.2
  let b := A.batch z.1
  lightUnits C.K b*C.stride + C.choiceCost b

theorem localCost_le (A : Kit) (hp : 0 < A.P.shots) (hk : A.units + 2*A.b.count ≤ k)
    (G : SimpleGraph V) (c : V → ℕ) (x y : V) (z : A.Setting × ℕ)
    (hz : z ∈ (A.prepare G c x y).support) : A.localCost c z.1 ≤ k*z.2 := by
  obtain ⟨hj,ht⟩ := A.prepare_debit G c x y hz
  let C := A.dial c z.1.1 z.1.2
  let b := A.batch z.1.1
  have hl : lightUnits C.K b + (b.count+b.count) + 2*b.count ≤ k :=
    (Nat.add_le_add_right (A.units_le hj) _).trans hk
  have hs : 1 ≤ C.stride := C.stride_pos hp
  calc
    _ = (lightUnits C.K b + (b.count+b.count))*C.stride + 2*b.count := by
      change lightUnits C.K b*C.stride + C.choiceCost b = _
      unfold choiceCost
      ring
    _ ≤ (lightUnits C.K b + (b.count+b.count) + 2*b.count)*C.stride := by
      conv_rhs => rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hs) _
    _ ≤ k*z.2 := Nat.mul_le_mul hl ht

end Kit
end PathPrinting.Electrical
