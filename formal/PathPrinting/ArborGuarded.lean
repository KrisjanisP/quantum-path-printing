module

public import PathPrinting.ArborCovering
public import PathPrinting.ArborScreenLine
public import PathPrinting.ArborScreenBounds
public import PathPrinting.ArborContact

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n a p b k r l w D : ℕ} {A X T Z G Y : Type}
  {B : Adapter (Fin n) A p r l} {P : Selector.Pinout (digits n) B}
  {C : Chip (naming n) B T Z} (L : Ingress.Leads P C) (s : Fin n)
  (W : Word (digits n+p) → Word r)

namespace Front
variable (R : Front n p) (V : BusView n (digits n) p R.span)
  (F : Ingress.Guard (digits n) G Y)
  (d : Bits.Driver b k) (hw : Bits.width b ≤ w) (m : Bits.Duo 7 w)
  (post : Option (Sym2 (Fin n)) → X) (null : X)

/-- Use the same parsed, screened reader inside the comparison and at
readout. The classical readout applies the numeric panel decoder. -/
def filtered : Result (R.Floor b k r l) X :=
  let H := V.face (naming n)
  let S := L.reader F s V.panel
  let t := S.drive H (fun y => Selector.raw W y.1) d hw m
  let f := L.output F s V.panel (Selector.raw W)
  ⟨t.2.1 + f.1,R.extra H (Ripple.total b k d.cost),
    Ripple.flatten (t.2.2 (Ripple.expand (R.begin b k r l))),
    R.finish b k post null f.2⟩

theorem filtered_spec [Fintype Z] (hc : C.Fits) (hf : F.Agrees (naming n) V.keep)
    (hd : R.span ≤ 27*digits n) {limit : ℕ} (hg : F.gates.length ≤ limit) :
    let x := R.routed s P W V d hw m post null
    let y := R.filtered L s W V F d hw m post null
    Reader.Within (Ingress.factor (digits n) p l limit) x.counts y.counts ∧
      y = {x with counts := y.counts} := by
  have hr := L.refines F s V.panel (Selector.raw W) V.mark hc hf hd hg
  obtain ⟨_,hm,he⟩ := hr.drive d hw m
  dsimp only [routed,filtered,BusView.face]
  rw [L.output_eq F s V.panel (Selector.raw W) V.mark V.keep]
  refine ⟨hm.add hr.decode_count,?_⟩
  rw [hr.decode_eq,he]

end Front

def gain (n a D l : ℕ) := Ingress.factor (digits n) (Nat.clog 2 D) l (120*(a+22)*(digits n)^3)

theorem gain_pos (n a D l : ℕ) : 1 ≤ gain n a D l := Nat.succ_pos _

variable {B : Adapter (Fin n) A (Nat.clog 2 D) r l}
  {P : Selector.Pinout (digits n) B} {C : Chip (naming n) B T Z}
  (L : Ingress.Leads P C) (W : Word (digits n+Nat.clog 2 D) → Word r)
  (m : Scratch (digits n))

def Order.filterRead (s : Fin n) (ha : a+22 ≤ digits n) :
    {X : Type} → (o : Order n a X) → o.Ready → Event n a X
  | _, .save _, _ => .pure ()
  | _, .flip, _ => .toss
  | _, .walk J, h =>
    let R := J.front (Nat.clog 2 D) (Line.positive ha)
    .read (R.filtered L s W (J.decode D (Fin.pos s) ha h) (J.screen D (Fin.pos s) ha h)
      (J.engine h) (J.fits ha h) m J.post J.null)

theorem Order.filterRead_spec [Fintype Z] (hc : C.Fits) (hD : D ≤ population n) (s : Fin n)
    (ha : a+22 ≤ digits n) (o : Order n a X) (h : o.Ready) :
    let x := o.route s ha P W m h
    let y := o.filterRead L W m s ha h
    Reader.Within (gain n a D l) x.fee y.fee ∧ y = x.retag y.fee := by
  cases o with
  | save | flip => exact ⟨Reader.Within.zero,rfl⟩
  | walk J =>
    change J.Ready at h
    have hg : (J.screen D (Fin.pos s) ha h).gates.length ≤ 120*(a+22)*(digits n)^3 := by
      rw [J.screen_eq]
      exact Screen.guard_length ha _ _
    have he := Front.filtered_spec L s W _ (J.decode D (Fin.pos s) ha h)
      (J.screen D (Fin.pos s) ha h) (J.engine h) (J.fits ha h) m J.post J.null
      hc (J.screen_agrees D (Fin.pos s) ha h) (J.span_le hD ha h _) hg
    exact ⟨he.1,congrArg Event.read he.2⟩

end PathPrinting.Forest.Arbor
