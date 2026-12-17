module

public import PathPrinting.ArborPanel
public import PathPrinting.ArborPulse

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical Slots
open scoped GraphFlow

structure Result (I X : Type) where
  counts : Reader.Counts
  other : Reader.Counts
  wave : I → ℝ
  answer : I → X

namespace Front

variable {n p b k r l W : ℕ} {A X : Type} [DecidableEq A] (R : Front n p)
  (V : BusView n (digits n) p R.span) (s : Fin n) (B : Adapter (Fin n) A p r l)
  (O : A → Word r)

abbrev Floor (b k r l : ℕ) := Ripple.Address b k (Bay R.span r l)

def begin (b k r l : ℕ) :=
  Comparison.input b k (place (ready R.span r l) R.loader.seed)

def finish (b k : ℕ) (post : Option (Sym2 (Fin n)) → X) (null : X)
    (read : Word R.span → Option (Sym2 (Fin n))) (y : R.Floor b k r l) : X :=
  let aux := (y.2.2.1,y.2.2.2.1.1)
  onBlank (zeroAncillas b k) post null (aux,read y.2.2.2.2.1.1)

/-- In addition to the script itself, allow for the pin loader, enable,
comparison wires, selection taps, local rotations and word operations.
The second component is a reservation, including on an idle head. -/
def extra (H : Physical.Head (Fin n) p R.span) (z : Ripple.Bill) : Reader.Counts :=
  (R.loader.price + 1 + z.extra + z.toggles + z.turns*H.rotations,z.turns*4+2)

/-- The oracle is an input to a fixed script. Measure all the registers,
including the failed comparison sectors, after the last fetch. -/
def fire (d : Bits.Driver b k) (hw : Bits.width b ≤ W) (m : Bits.Duo 7 W)
    (post : Option (Sym2 (Fin n)) → X) (null : X) : Result (R.Floor b k r l) X :=
  let t := (V.reader (naming n) B s).drive (V.face (naming n)) O d hw m
  let f := V.decode (naming n) B s O
  ⟨t.2.1 + f.1,R.extra (V.face (naming n)) (Ripple.total b k d.cost),
    Ripple.flatten (t.2.2 (Ripple.expand (R.begin b k r l))),
    R.finish b k post null f.2⟩

theorem fire_eq (d : Bits.Driver b k) (hw : Bits.width b ≤ W) (m : Bits.Duo 7 W)
    (post : Option (Sym2 (Fin n)) → X) (null : X) :
    let H := V.face (naming n)
    let y := R.fire V s B O d hw m post null
    y = ⟨(Ripple.total b k d.cost).turns • Reader.shiftCost H l + Reader.readCost H l,
      R.extra H (Ripple.total b k d.cost),
      d.fire hw (H.step B O s) m (R.begin b k r l),
      R.finish b k post null (H.emit B O s)⟩ := by
  let H := V.face (naming n)
  have hr := Reader.build_fits H B s
  obtain ⟨hf,hg⟩ := V.scripts (naming n) B s (H := H) rfl O
  have he := hr.drive O d hw m
  have hc := d.wired_cost hw (H.step B O s) m
  have hu : ((Reader.build H B s).decode H O).2 = H.emit B O s := funext (hr.decode O)
  dsimp only [fire]
  rw [hf,hg,he.2.1,he.2.2,hc.2,(hr.costs O).2,hu]
  rfl

variable {R V B O} {G : SimpleGraph (Fin n)} {P : Ports G p}
  {J w : ℕ} {μ : PMF X} {S : WalkReadout (Fin n) X}
  (hf : R.Fitted S G P (V.face (naming n))) (ho : B.Supplies O P)
  (ht : S.Realizes J μ w)

include hf ho ht in
theorem Fitted.measures (post : Option (Sym2 (Fin n)) → X) (hp : S.Reports post)
    {d : Bits.Driver (precisionBits J S.prec) (precisionStages J S.prec)}
    {j : Bits.ClockIn (precisionBits J S.prec)}
    (hd : d = Bits.immediate j _) (hj : j.val = J)
    (hw : Bits.width (precisionBits J S.prec) ≤ W) (m : Bits.Duo 7 W) :
    let y := R.fire V s B O d hw m post S.null
    BornOn y.wave y.answer μ := by
  obtain ⟨e,U,hr,hi⟩ := hf
  let M : Deck (Fin n) S.Slot p := ⟨⟨_,e,R.loader,U⟩,V.face (naming n)⟩
  let b := precisionBits J S.prec
  let k := precisionStages J S.prec
  let E := framed b k (M.slot r l)
  have tr : Tracks (ready R.span r l) U ((V.face (naming n)).step B O s) R.loader.seed :=
    Or.inl (hi.step ho s)
  have hz : d.fire hw ((V.face (naming n)).step B O s) m (R.begin b k r l) =
      padAmplitude E (S.state J) := by
    rw [begin,hd,tr.immediate j,hj,PinProgram.seed_eq hr.prepare,hr.tracks.register,
      Ripple.inject_trans]
    change Ripple.inject _ (S.evolve J (S.initial J)) = _
    rw [S.evolve_initial]
    rfl
  dsimp only
  rw [fire_eq]
  dsimp only
  rw [hz]
  refine ht.2.1.pad_supported ht.1 E _ S.null ?_
  intro i hn
  change onBlank (zeroAncillas b k) post S.null
    (i.1,(V.face (naming n)).emit B O s (e i.2)) = S.read J i
  have hx : (V.face (naming n)).emit B O s (e i.2) = S.token i.2 :=
    hi.emit ho s J i.1 i.2 hn
  rw [hx,WalkReadout.read]
  dsimp only [b,k]
  by_cases h : i.1 = zeroAncillas (precisionBits J S.prec) (precisionStages J S.prec) <;>
    simp only [onBlank,hp i.2,h,↓reduceIte]

include hf ho ht in
theorem Fitted.at_precision {prec : ℕ} (he : S.prec = prec)
    (post : Option (Sym2 (Fin n)) → X) (hp : S.Reports post) (null : X) (hn : S.null = null)
    {d : Bits.Driver (precisionBits J prec) (precisionStages J prec)}
    {j : Bits.ClockIn (precisionBits J prec)}
    (hd : d = Bits.immediate j _) (hj : j.val = J)
    (hw : Bits.width (precisionBits J prec) ≤ W) (m : Bits.Duo 7 W) :
    let y := R.fire V s B O d hw m post null
    BornOn y.wave y.answer μ := by
  subst prec null
  exact Fitted.measures s hf ho ht post hp hd hj hw m

end Front
end PathPrinting.Forest.Arbor
