module

public import PathPrinting.ArborPhasePlug
public import PathPrinting.ArborPulseWithin
public import PathPrinting.ArborLamp

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n a p d b k r l w : ℕ} {A X T Z G Y : Type}
  {B : Adapter (Fin n) A p r l} {P : Selector.Pinout (digits n) B}
  {C : Chip (naming n) B T Z} (L : Ingress.Leads P C) (s : Fin n)
  (W : Word (digits n+p) → Word r)
  (F : Ingress.Guard (digits n) G Y) (f : TagFields (population n))

theorem halo_price (P : Selector.Pinout (digits n) B) (V : BusView n (digits n) p d)
    (hu : 22 ≤ digits n) (hd : d ≤ 27*digits n) :
    let H := V.face (naming n)
    Halo.price (naming n) f p r l V.panel ≤
      Halo.allowance (digits n) r l * ((P.reader s H).turn H (Selector.raw W)).1.2 := by
  intro H
  rw [(P.reader_counts s H W).1]
  obtain ⟨J,g,t⟩ := V
  cases J with
  | idle => exact Nat.zero_le _
  | live q owners =>
    apply (Halo.price_le (naming n) f (.live q owners) r l hu hd).trans
    apply Nat.le_mul_of_pos_right
    change 0 < 1*(8*(l+1)+3) + _
    omega

theorem indicator_price (P : Selector.Pinout (digits n) B) (V : BusView n (digits n) p d)
    (hu : 22 ≤ digits n) (hd : d ≤ 27*digits n) :
    let H := V.face (naming n)
    Halo.endpointCost n (digits n) p V.panel ≤
      Halo.allowance (digits n) r l * ((P.reader s H).decode H (Selector.raw W)).1.2 := by
  intro H
  rw [(P.reader_counts s H W).2]
  obtain ⟨J,g,t⟩ := V
  cases J with
  | idle => exact Nat.zero_le _
  | live q owners =>
    apply (Halo.endpointCost_le (.live q owners : Panel n (digits n) p _)).trans
    have h : digits n ≤ (digits n)^2 := by
      rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    apply le_trans _ (Nat.le_mul_of_pos_right _ (show 0 < (Selector.inflate n (digits n) p
      (Reader.readCost H l)).2 by change 0 < 1*(4*(l+1)+1) + _; omega))
    unfold Halo.allowance
    omega

namespace Front

variable (R : Front n p) (J : Panel n (digits n) p R.span)
  (c : Bits.Driver b k) (hw : Bits.width b ≤ w) (m : Bits.Duo 7 w)
  (post : Option (Sym2 (Fin n)) → X) (null : X)

def reserve (z : Ripple.Bill) : Reader.Counts :=
  ((Primer.program R.loader).length + 1 + z.extra + z.toggles + z.turns*Halo.rotations J,
    z.turns*4+2)

theorem reserve_eq (V : BusView n (digits n) p R.span) (z : Ripple.Bill) :
    R.reserve V.panel z = R.extra (V.face (naming n)) z := by
  rw [reserve,Primer.program_length,Halo.rotations_eq (naming n) V.panel V.keep V.mark]
  rfl

/-- No target predicate or vertex projector is supplied. The pulse
reads the label and tests the numeric tag data for itself. -/
def judged : Result (R.Floor b k r l) X :=
  let S := L.reader F s J
  let u := Halo.pulse (naming n) f J S (fun y => Selector.raw W y.1)
  let t := Reader.Pulse.drive u c hw m
  let v := L.indicate F s J (Selector.raw W)
  ⟨t.2.1 + v.1,R.reserve J (Ripple.total b k c.cost),
    Ripple.flatten (t.2.2 (Ripple.expand (R.powerOn b k r l))),
    R.report b k post null v.2⟩

theorem judged_spec [Fintype Z] (hc : C.Fits) (V : BusView n (digits n) p R.span)
    (hf : F.Agrees (naming n) V.keep)
    (hm : ∀ a, (Halo.targets (population n) f p).bit (Fin.castLE (naming n) a) = V.mark a)
    (hu : 22 ≤ digits n) (hd : R.span ≤ 27*digits n) {limit : ℕ} (hg : F.gates.length ≤ limit) :
    let x := R.routed s P W V c hw m post null
    let y := R.judged L s W F f V.panel c hw m post null
    Reader.Within (Ingress.factor (digits n) p l limit + Halo.allowance (digits n) r l)
      x.counts y.counts ∧ y = {x with counts := y.counts} := by
  let H := V.face (naming n)
  let S := L.reader F s V.panel
  let O := fun y : Ingress.Socket Z Y (digits n) p (Ingress.cells V.panel) => Selector.raw W y.1
  let u := (P.reader s H).turn H (Selector.raw W)
  let t := Halo.pulse (naming n) f V.panel S O
  have hr := L.refines F s V.panel (Selector.raw W) V.mark hc hf hd hg
  have ht : t = ((S.turn H O).1 + (0,Halo.price (naming n) f p r l V.panel),(S.turn H O).2) :=
    Halo.pulse_eq V.keep (naming n) f V.panel S O hm
  have he : t.2 = u.2 := by rw [ht]; exact hr.turn_eq
  have hp : Reader.Within (Ingress.factor (digits n) p l limit + Halo.allowance (digits n) r l)
      u.1 t.1 := by
    rw [ht]
    exact hr.turn_count.pay (halo_price s W f P V hu hd)
  have h := Reader.Pulse.within hp he c hw m
  unfold u at h
  rw [Reader.Pulse.drive_eq] at h
  obtain ⟨_,hg',he'⟩ := h
  dsimp only [routed,judged]
  rw [L.indicate_eq,L.output_eq F s V.panel _ V.mark V.keep,reserve_eq,powerOn_eq,report_eq]
  refine ⟨hg'.add (hr.decode_count.pay (indicator_price s W P V hu hd)),?_⟩
  dsimp only [t,S,H,O,BusView.face] at he' ⊢
  rw [he',hr.decode_eq]

end Front
end PathPrinting.Forest.Arbor
