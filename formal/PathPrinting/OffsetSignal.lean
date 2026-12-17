module

public import PathPrinting.OffsetLaw
public import PathPrinting.TypedMeter
public import PathPrinting.CutWire

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Beam
open Physical Slots Forest Schedule
open scoped GraphFlow

variable {V A X : Type} [Fintype V] {G D : SimpleGraph V} {p q l r u J a : ℕ}
  {P : Ports G p} {B : Adapter V A p r l} {O : A → Word r}

abbrev Dirt := ∀ J a : ℕ, Tape J a

/-- Common to all subgraphs, exponents, signs, clocks and continuations. -/
structure Bench (P : Ports G p) (B : Adapter V A p r l) (O : A → Word r) (u : ℕ) where
  supplied : B.Supplies O P
  room : 2 ≤ 2^p
  fits : ∀ v, Forest.ports G v ≤ 2^p
  label : V ↪ Word u
  scratch : Dirt

namespace Bench
variable (b : Bench P B O u) (hd : Cuts G D) (q : ℕ) (x y : V) (neg : Bool) (hj : 2 ≤ J)
  (a : ℕ) (post : Post D p X) (null : X)

theorem live (w : Word (u+1+(p+q))) (z : Contact V (Fin (2^p)))
    (hz : (scan (bus b.label p q) x B O (hd.wire b.label)).2 w = some z) :
    D.Adj z.1.1 z.2.1 := by
  obtain ⟨_,hf⟩ := P.pair_offset_wiring hd.le b.room b.fits x x q
  exact scan_live _ hf hd.le b.supplied (hd.wire_keeps b.label) _ _ hz

/-- Every basis value has a packet field, even when the ancilla check
masks its reply. A probe also executes the terminal batch. -/
def expose :
    DriverMeter × (Floor J a (u+1+(p+q)) r l → ℝ) ×
      (Floor J a (u+1+(p+q)) r l → Option (Contact V (Fin (2^p))) × X) :=
  let enc := bus b.label p q
  let f := hd.wire b.label
  let v := sweep b.room enc x y neg f hj a B O (b.scratch J a)
  let t := scan enc x B O f
  (⟨steps J a,0,1,v.1.1+t.1.1,v.1.2+t.1.2,0⟩,v.2,
    report D t.2 (b.live hd q x) post null)

theorem exposure :
    (b.expose hd q x y neg hj a post null).1 =
      ⟨steps J a,0,1,steps J a*(4*(l+1))+2*(l+1),steps J a*(8*(l+1)+3)+(4*(l+1)+1),0⟩ := by
  simp only [expose,sweep_count,scan_count,turns]

variable {q x y neg a post null} {μ : PMF X}
  (hs : Shows P D q x y neg J a post null μ)

include hs in
theorem signal :
    let t := b.expose hd q x y neg hj a post null
    BornOn t.2.1 (fun i => (t.2.2 i).2) μ := by
  obtain ⟨_,hf⟩ := P.pair_offset_wiring hd.le b.room b.fits x y q
  simp only [expose,sweep_eq hf _ hd.le b.fits b.supplied (hd.wire_keeps b.label)]
  apply hs.2.pad_supported hs.1 _ _ null
  intro i _
  exact congrArg Prod.snd
    (report_eq (bus b.label p q) hf hd.le b.supplied (hd.wire_keeps b.label) post null (neg := neg)
      (J := J) (a := a) i)

/-- Read the distribution from the amplitudes. The target law is used
only in the proof of normalization. -/
def read (hs : Shows P D q x y neg J a post null μ) : DriverMeter × PMF X :=
  let t := b.expose hd q x y neg hj a post null
  (t.1,BornOn.observe t.2.1 (fun i => (t.2.2 i).2) (b.signal hd hj hs).1)

include hs in
theorem read_eq : b.read hd hj hs =
    (⟨steps J a,0,1,steps J a*(4*(l+1))+2*(l+1),steps J a*(8*(l+1)+3)+(4*(l+1)+1),0⟩,μ) :=
  Prod.ext (b.exposure hd q x y neg hj a post null) (b.signal hd hj hs).observe_eq

include hs in
theorem read_valid : DriverMeter.Valid l (b.read hd hj hs).1 := by
  have hl := (precisionStages_bounds J a hj).1
  have he : 4 ≤ J*(a+2) := by nlinarith
  have hw : 1 ≤ steps J a := by rw [steps,Comparison.walk_steps]; omega
  simp only [read_eq,DriverMeter.Valid,hw,Nat.add_zero,one_mul,and_self]

end Bench
end PathPrinting.Electrical.Beam
