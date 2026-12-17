module

public import PathPrinting.ShotKeys
public import PathPrinting.ShotJump

@[expose] public section
namespace PathPrinting.Electrical

namespace Board

theorem shelf_slot {m K L : ℕ} (R : Rules) (h : K ≤ L) (j : Fin (K+3)) :
    shelf m L R (slot h j) = switches m L R (2^j.val) := rfl

end Board

noncomputable section
namespace Dial
open Board

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V}
  {w : Bounds} (S : Socket G I) (C : Dial V) (r : Reserve w G D C.P)
  (hp : 0 < C.P.shots) (R : Rules) (B : ℝ) (m : ℕ)
  (k : Gates C.P.shots (5*w.N)) (hk : k = gates (switches C.P.shots (5*w.N) R B))

abbrev Packed (V : Type) (m L : ℕ) := (V × V) × Datum m L

def expand {L t : ℕ} (a : Packed V t L) : Frame V := (a.1,unpack a.2)

/-- The measured counts control steering and both band searches. The
same count tuple determines the centre and the width for every retry. -/
def fireBy (last : Bool) (a : Packed V C.P.shots (5*w.N)) :
    FixedRead (stock S C.c w) (jumpUnits m*C.stride)
      (C.fire D R m (expand a) (spanWidth R B last a.2)) := by
  have ha : k.steer a.2 = true ↔ turn R.q*(expand a).2.hat ≤ (expand a).2.z ∧
      (expand a).2.z ≤ (1-turn R.q)*(expand a).2.hat := by rw [hk]; exact aim_iff R B a.2
  unfold fire guarded
  refine if ht : k.steer a.2 then ?_ else ?_
  · rw [ite_eq_left (ha.mp ht),jumpUnits,Nat.mul_assoc,Nat.mul_assoc (m+1),
      Nat.add_mul 1,Nat.add_mul 1,one_mul]
    have hq : a.2.1.val ≤ 5*w.N := Nat.le_of_lt_succ a.2.1.isLt
    refine FixedRead.jumpBy (X := Triple C.P.shots)
      (ν := fun v => (C.triplet D a.1.1 a.1.2 v (heightOf a.2)).map Prod.fst)
      ?_ ?_ (fun v => C.readTriple S r a.1.1 a.1.2 v _ hq) _ _ _ _
      (reading (heightOf a.2)) (fun v => C.triplet_read D a.1.1 a.1.2 v _)
      (k.band last a.2) ?_
    · exact FixedRead.ask (.inl ⟨.edge C.P D r.cuts.le a.1.1 a.1.2 _ C.i,r.current hq⟩)
        (Nat.le_mul_of_pos_left _ hp)
    · exact FixedRead.ask (.inl ⟨.flip,()⟩) (C.stride_pos hp)
    · rw [hk]
      exact fun right x => inBand_iff R B a.2 last right x
  · rw [ite_eq_right (mt ha.mpr ht)]
    exact FixedRead.pure _ _ _

def optionalBy (a : Packed V C.P.shots (5*w.N)) :
    FixedRead (stock S C.c w) (jumpUnits m*C.stride) (C.optional D R B m (expand a)) := by
  have ho : k.final a.2 = true ↔ R.B₀ ≤ B ∧ R.a*B ≤ (expand a).2.hat := by
    rw [hk]
    exact extraJump_iff R B a.2
  unfold optional
  refine if ht : k.final a.2 then ?_ else ?_
  · rw [ite_eq_left (ho.mp ht)]
    exact C.fireBy S r hp R B m k hk true a
  · rw [ite_eq_right (mt ho.mpr ht)]
    exact FixedRead.pure _ _ _

end Dial
end
end PathPrinting.Electrical
