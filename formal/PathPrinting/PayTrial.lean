module

public import PathPrinting.PayTest
public import PathPrinting.PayLight

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open SimpleGraph Paid

local instance payBool : MeasurableSpace Bool := ⊤

def examUnits (K : ℕ) (b : Batch) := b.repeats * testUnits K b.m b.n

def lightUnits (K : ℕ) (b : Batch) := b.count + b.count*(2*examUnits K b)

variable {V : Type} [Fintype V] {G D : SimpleGraph V} (C : Dial V) (hd : D ≤ G)
  (hp : 0 < C.P.shots) {k : ℕ} (hk : 0 < k) {Q : Pricing} {L : ℕ}

theorem amplify_with (ht : C.Tickets Q D L) (hl : 4+C.K+C.g ≤ L) (hp : 0 < C.P.shots)
    (x y : V) (R : Rules) (B : ℝ) (b : Batch) (e : D.edgeSet) (u : V) :
    Subsidy Q k (examUnits C.K b*C.stride)
      (amplify (C.test D R B b.m b.n x y e u) b.repeats b.runPrice R.rate) := by
  unfold amplify examUnits
  rw [Nat.mul_assoc]
  exact (Subsidy.row (C.test_with ht hl hp R B b.m b.n x y e u) k b.repeats b.runPrice).send _

theorem exam_with (ht : C.Tickets Q D L) (hl : 4+C.K+C.g ≤ L) (hp : 0 < C.P.shots)
    (hk : 0 < k) (x y : V) (R : Rules) (B : ℝ) (b : Batch) (hb : b.K ≤ L)
    (e : D.edgeSet) (u v : V) :
    Subsidy Q k (examUnits C.K b*C.stride) (C.exam D x y R B b e u v) := by
  unfold exam
  apply (C.amplify_with ht hl hp x y R B b e u (k := k)).seq (b := 0)
  intro a
  split
  · exact (Subsidy.paid (C.screen_with ht.base b.K hb x y u v _) hk).send _
  · exact Subsidy.ret _ _ _ _

include hd hp

theorem amplify_code (x y : V) (R : Rules) (B : ℝ) (b : Batch) (e : D.edgeSet) (u : V) :
    Subsidy (Shot G C.c) k (examUnits C.K b*C.stride)
      (amplify (C.test D R B b.m b.n x y e u) b.repeats b.runPrice R.rate) :=
  C.amplify_with (C.tickets hd (4+C.K+C.g)) le_rfl hp x y R B b e u

include hk

theorem exam_code (x y : V) (R : Rules) (B : ℝ) (b : Batch) (e : D.edgeSet) (u v : V) :
    Subsidy (Shot G C.c) k (examUnits C.K b*C.stride) (C.exam D x y R B b e u v) :=
  C.exam_with (C.tickets hd (max (4+C.K+C.g) b.K)) (le_max_left _ _) hp hk
    x y R B b (le_max_right _ _) e u v

theorem trial_code (x y : V) (R : Rules) (B : ℝ) (b : Batch) (t : Finset ℕ)
    (d : Fin b.count → Option D.edgeSet) (i : Fin b.count) :
    Subsidy (Shot G C.c) k (2*examUnits C.K b*C.stride) (C.trial D x y R B b t d i) := by
  unfold trial
  split
  · cases h : d i with
    | none => exact Subsidy.ret _ _ _ _
    | some e =>
      rw [two_mul,Nat.add_mul]
      exact (C.exam_code hd hp hk x y R B b e _ _).seq fun _ =>
        (C.exam_code hd hp hk x y R B b e _ _).send _
  · exact Subsidy.ret _ _ _ _

/-- The first row reserves one stride per draw and the full two-way
amplification allowance at every trial, even for discarded entries. -/
theorem light_code (x y : V) (R : Rules) (b : Batch) :
    Subsidy (Shot G C.c) k (lightUnits C.K b*C.stride) (C.light D x y R b) := by
  rw [lightUnits,Nat.add_mul,Nat.mul_assoc b.count (2*_)]
  exact (C.selection_code hd hp hk x y b.K b.count (b.keep R) b.drawPrice).seq fun z =>
    (Subsidy.collect (C.trial_code hd hp hk x y R z.2.2 b z.2.1 z.1)).send _

end PathPrinting.Electrical.Dial
