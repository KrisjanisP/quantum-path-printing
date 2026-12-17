module

public import PathPrinting.ArborIndicator
public import PathPrinting.ArborPrimer

@[expose] public section
noncomputable section
namespace PathPrinting.Physical

variable {n u p d b k r l : ℕ} {A T Z G Y : Type}

def Primer.seed (c : PinProgram d) : State d :=
  let y := (Primer.program c).foldl (fun x g => g.act x) (blank d)
  WithLp.toLp 2 (fun z => if z.2 = zero d then y (false,z.1) else 0)

theorem Primer.seed_eq (c : PinProgram d) : Primer.seed c = c.seed := by
  rw [seed,program_run]
  rfl

namespace Halo

def accepted (z : Slots.Ancillas b k) :=
  (empty k).bit (indexBits k z.1) && (empty b).bit z.2

theorem accepted_eq (z : Slots.Ancillas b k) :
    accepted z = decide (z = Slots.zeroAncillas b k) := by
  have h : digits k 0 = zero k := by funext i; simp [digits_val,zero]
  have hz : indexBits k (zero k) = 0 := h ▸ indexBits_digits k 0
  rw [accepted,empty_bit,empty_bit,← hz]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,Equiv.apply_eq_iff_eq,Slots.zeroAncillas,
    Prod.ext_iff]
  rfl

def acceptanceCost (b k : ℕ) := (empty k).cost + (empty b).cost + 1

theorem acceptanceCost_eq (b k : ℕ) : acceptanceCost b k = 4*(b+k)+7 := by
  simp only [acceptanceCost,Test.cost_eq,empty,Ripple.program_length]
  omega

end Halo

namespace Ingress

variable {h : n ≤ 2^u} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout u B} {C : Chip h B T Z}
  (L : Leads P C) (F : Guard u G Y) (s : Fin n)
  (J : Panel n u p d) (O : Selector.Label u p → Word r)

/-- Take the same final fetch on a measured source word. Reserve the full
endpoint test even when the words agree or the first validity check fails. -/
def Leads.indicate : Reader.Counts × (Word d → Option (Sym2 (Fin n))) :=
  let t := L.reader F s J
  let f := t.read.run (fun y => O y.1)
  (((f.1,f.2.1) : Reader.Counts) + (0,Halo.endpointCost n u p J),fun x =>
    let z := f.2.2 true (ready d r l (x,zero d),t.home)
    Halo.endpoints h p J x z.1.1.2)

theorem Leads.indicate_eq :
    let x := L.output F s J O
    L.indicate F s J O = (x.1 + (0,Halo.endpointCost n u p J),x.2) := by
  simp only [indicate,output,Halo.endpoints_eq]

end Ingress
end PathPrinting.Physical

namespace PathPrinting.Forest.Arbor.Front
open Physical

variable {n p b k r l : ℕ} {X : Type} (R : Front n p)

def powerOn (b k r l : ℕ) :=
  Comparison.input b k (place (ready R.span r l) (Primer.seed R.loader))

theorem powerOn_eq (b k r l : ℕ) : R.powerOn b k r l = R.begin b k r l := by
  rw [powerOn,Primer.seed_eq]
  rfl

def report (b k : ℕ) (post : Option (Sym2 (Fin n)) → X) (null : X)
    (read : Word R.span → Option (Sym2 (Fin n))) (y : R.Floor b k r l) : X :=
  let z := (y.2.2.1,y.2.2.2.1.1)
  if Halo.accepted z then post (read y.2.2.2.2.1.1) else null

theorem report_eq (post : Option (Sym2 (Fin n)) → X) (null : X)
    (read : Word R.span → Option (Sym2 (Fin n))) :
    R.report b k post null read = (R.finish b k post null read : R.Floor b k r l → X) := by
  funext y
  simp only [report,finish,Halo.accepted_eq,decide_eq_true_eq,onBlank]

end PathPrinting.Forest.Arbor.Front
