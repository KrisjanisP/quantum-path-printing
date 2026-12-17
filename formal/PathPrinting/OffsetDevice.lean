module

public import PathPrinting.OffsetGrant
public import PathPrinting.PortTerminal

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Beam
open Physical Slots Forest Schedule
open scoped GraphFlow

variable {V A X : Type} {p q d r l J a : ℕ}

abbrev Tape (J a : ℕ) := Bits.Duo 7 (Bits.width (precisionBits J a))
abbrev Floor (J a d r l : ℕ) :=
  Ripple.Address (precisionBits J a) (precisionStages J a) (Bay d r l)

def setting (hj : 2 ≤ J) (a : ℕ) : Bits.ClockIn (precisionBits J a) :=
  ⟨J,hj,(Comparison.precision_grid J a hj 0).1⟩

/-- Choose the arithmetic tape from the clock and precision alone. -/
def engine (hj : 2 ≤ J) (a : ℕ) :
    {z : Bits.Driver (precisionBits J a) (precisionStages J a) // z.Valid (setting hj a)} :=
  Classical.choice (by
    obtain ⟨_,h⟩ := Bits.drivers (precisionBits J a) (precisionStages J a)
    obtain ⟨z,_,hz⟩ := h (setting hj a)
    exact ⟨z,hz⟩)

def pins (hp : 2 ≤ 2^p) (enc : V × Loc p q ↪ Word d) (x y : V) : Bool ↪ Word d where
  toFun b := enc (if b then x else y,.inr (pairOffset q hp b))
  inj' := by
    intro b c h
    have he := congrArg Fin.val (Sum.inr.inj (congrArg Prod.snd (enc.injective h)))
    change b.toNat = c.toNat at he
    cases b <;> cases c <;> simp_all

def head (hp : 2 ≤ 2^p) (enc : V × Loc p q ↪ Word d) (x y : V)
    (retain : V → V → Bool) : Physical.Head V p d :=
  .live enc ∅ (offsetPinTest (fun b : Bool => if b then x else y) (pairOffset q hp) enc) retain

/-- The two addresses, sign, clock and filter drive the scripts. The
logical index of a spare is never an operand of the device. -/
def sweep (hp : 2 ≤ 2^p) (enc : V × Loc p q ↪ Word d) (x y : V) (neg : Bool)
    (retain : V → V → Bool) (hj : 2 ≤ J) (a : ℕ)
    (B : Adapter V A p r l) (O : A → Word r) (m : Tape J a) :
    Reader.Counts × (Floor J a d r l → ℝ) :=
  let H := head hp enc x y retain
  let t := (Reader.build H B x).drive H O (engine hj a).val le_rfl m
  let boot := scanPair (pins hp enc x y) neg
  let start := Comparison.input (precisionBits J a) (precisionStages J a)
    (place (ready d r l) boot.seed)
  (t.2.1,Ripple.flatten (t.2.2 (Ripple.expand start)))

def turns (l w : ℕ) : Reader.Counts := (w*(4*(l+1)),w*(8*(l+1)+3))

theorem sweep_count (hp : 2 ≤ 2^p) (enc : V × Loc p q ↪ Word d) (x y : V) (neg : Bool)
    (retain : V → V → Bool) (hj : 2 ≤ J) (a : ℕ)
    (B : Adapter V A p r l) (O : A → Word r) (m : Tape J a) :
    (sweep hp enc x y neg retain hj a B O m).1 = turns l (steps J a) := by
  let H := head hp enc x y retain
  let z := (engine hj a).val
  have hr := ((Reader.build_fits H B x).drive O z le_rfl m).2.1
  rw [(z.wired_cost le_rfl _ m).2] at hr
  refine hr.trans ?_
  simp [Reader.shiftCost,H,head,Head.active,turns,steps,Comparison.walk_steps,Ripple.total,
    Prod.smul_mk]

variable [Fintype V] {G D : SimpleGraph V} {P : Ports G p} {hp : 2 ≤ 2^p} {x y : V}
  {e : Wiring (Balls.pair D (fun _ => 2^p) x y (2^q)) p q}
  (hf : P.OffsetFits e (pairOffset q hp))
  (enc : V × Loc p q ↪ Word d)

include hf in
theorem boot_eq (neg : Bool) :
    (scanPair (pins hp enc x y) neg).run = Ripple.inject (parked (e.address enc))
      (start _ _ Slots.scale (signs (signOf neg))).ofLp := by
  have he : pins hp enc x y = Function.Embedding.inl.trans (e.address enc) := by
    apply Function.Embedding.ext
    intro b
    exact congrArg enc (hf.pin b).symm
  rw [scanPair_run,he]
  exact (start_inject (e.address enc) Slots.scale (signs (signOf neg))).symm

abbrev PairLaw (D : SimpleGraph V) (p q : ℕ) (x y : V) (neg : Bool) (a : ℕ) :=
  WalkReadout.pair D x y (fun _ => 2^p) (2^q) (signOf neg) a

include hf in
theorem sweep_eq (hd : D ≤ G) (hc : ∀ v, Forest.ports G v ≤ 2^p)
    {B : Adapter V A p r l} {O : A → Word r} (hb : B.Supplies O P)
    {retain : V → V → Bool} (hk : Adapter.Keeps G D retain)
    (neg : Bool) (hj : 2 ≤ J) (m : Tape J a) :
    (sweep hp enc x y neg retain hj a B O m).2 =
      padAmplitude (framed (precisionBits J a) (precisionStages J a)
        (loaded r l (e.address enc))) ((PairLaw D p q x y neg a).state J) := by
  let L := PairLaw D p q x y neg a
  let H := head hp enc x y retain
  let z := (engine hj a).val
  let b := scanPair (pins hp enc x y) neg
  have hstart : place (ready d r l) b.seed =
      place (loaded r l (e.address enc)) L.pinState := by
    have hv : b.run = Ripple.inject (parked (e.address enc)) L.pinState.ofLp :=
      boot_eq hf enc neg
    rw [PinProgram.seed_eq hv]
    exact congrArg (WithLp.toLp 2)
      (Ripple.inject_trans (clean (e.address enc)) (ready d r l) L.pinState.ofLp)
  have ht : Physical.Tracks (Physical.loaded r l (e.address enc)) L.walk
      (H.step B O x) L.pinState := by
    have h := hf.active hd (Search.net_ok D) ∅ (Ports.pair_valid hd hp hc x y q)
      (show Slots.scale ≠ 0 by unfold Slots.scale; positivity) hb hk enc x L.pinState
    change Physical.Tracks _ (Reflection.walkCLM _
      ((Balls.pair D (fun _ => 2^p) x y (2^q)).vertexProjector (↑(2^q : ℕ)) Slots.scale ∅))
      _ _
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact h
  have hr := ((Reader.build_fits H B x).drive O z le_rfl m).2.2
  simp only [sweep,H,z,b] at hr hstart ⊢
  rw [hr,hstart]
  change z.fire le_rfl (H.step B O x) m
    (Comparison.input _ _ (place (loaded r l (e.address enc)) L.pinState)) = _
  rw [ht.fire (engine hj a).property]
  change Ripple.inject _ (L.evolve J (L.initial J)) = _
  rw [L.evolve_initial]
  rfl

end PathPrinting.Electrical.Beam
