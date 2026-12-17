module

public import PathPrinting.QueryTable
public import PathPrinting.JointTally

@[expose] public section
noncomputable section
namespace PathPrinting

namespace Physical.Reader

/-- The two counts share a common decomposition into live turns and
terminal fetches. Idle heads can have a positive debit but no script. -/
def Inventory (l w : ℕ) (b : Counts) : Prop :=
  ∃ turns reads : ℕ, reads ≤ turns ∧ turns ≤ w ∧
    b.1 = turns*(4*(l+1)) + reads*(2*(l+1)) ∧
    b.2 = turns*(8*(l+1)+3) + reads*(4*(l+1)+1)

variable {l w v : ℕ} {b c : Counts}

theorem Inventory.zero (l w : ℕ) : Inventory l w 0 :=
  ⟨0,0,le_rfl,Nat.zero_le _,by simp,by simp⟩

theorem Inventory.add (a : Inventory l w b) (d : Inventory l v c) :
    Inventory l (w+v) (b+c) := by
  obtain ⟨t,r,hr,ht,h₁,h₂⟩ := a
  obtain ⟨T,R,hR,hT,h₃,h₄⟩ := d
  refine ⟨t+T,r+R,Nat.add_le_add hr hR,Nat.add_le_add ht hT,?_,?_⟩
  · change b.1+c.1 = _
    rw [h₁,h₃]; ring
  · change b.2+c.2 = _
    rw [h₂,h₄]; ring

theorem Inventory.bound (a : Inventory l w b) :
    b.1 ≤ 6*(l+1)*w ∧ b.2 ≤ (12*(l+1)+4)*w := by
  obtain ⟨t,r,hr,ht,h₁,h₂⟩ := a
  have hrw := hr.trans ht
  rw [h₁,h₂]
  constructor
  · refine (Nat.add_le_add (Nat.mul_le_mul_right _ ht) (Nat.mul_le_mul_right _ hrw)).trans ?_
    exact le_of_eq (by ring)
  · refine (Nat.add_le_add (Nat.mul_le_mul_right _ ht) (Nat.mul_le_mul_right _ hrw)).trans ?_
    exact le_of_eq (by ring)

theorem Inventory.ratio (a : Inventory l w b) : 4*b.2 ≤ 11*b.1 := by
  obtain ⟨t,r,_,_,h₁,h₂⟩ := a
  rw [h₁,h₂]
  nlinarith [Nat.zero_le (t*l),Nat.zero_le (r*l)]

end Physical.Reader

namespace Forest
open Physical
open scoped GraphFlow
variable {V A S X : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a w u j r l : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X}
  {P : Ports G j} {label : V ↪ Word u}
  {B : Adapter V A j r l} {O : A → Word r}

theorem ClockReading.Device.Valid.inventory
    {z : ClockReading p a c T X μ w} {D : z.Device j} {d : z.Engine}
    (hd : z.Priced u d) (h : D.Valid P label) (hb : B.Supplies O P)
    {R : Reader A D.deck.rig.width r l} (hr : R.Fits D.deck.face B s) (m : Scratch u) :
    Reader.Inventory l w (h.measureBoth hd hb hr m).2.1 := by
  change Reader.Inventory l w (D.experiment hd R O m).2.1
  have ht : (d.wired hd.fits (D.deck.face.step B O s) m).2.1.turns = w := by
    rw [(d.wired_cost hd.fits (D.deck.face.step B O s) m).2]
    simpa [Ripple.total] using z.readout_law.price.symm
  rw [(experiment_eq hd hr m).2.1,ht]
  let e := D.deck.face.active
  refine ⟨w*e,e,Nat.le_mul_of_pos_left _ z.invoice_pos,?_,?_,?_⟩
  · simpa using Nat.mul_le_mul_left w D.deck.face.active_le
  · simp [Reader.shiftCost,Reader.readCost,smul_eq_mul,e,Nat.mul_assoc]
  · simp [Reader.shiftCost,Reader.readCost,smul_eq_mul,e,Nat.mul_assoc]

theorem ClockCommand.inventory (hb : B.Supplies O P)
    (q : ClockCommand p a c T S) (d : q.Engine) (hd : q.Priced u d)
    (b : q.ModuleAt j) (h : q.Installed P label b) (m : Scratch u) :
    let y := q.instrument label hb d hd b h m
    Reader.Inventory l (Flat.debit y.1) y.2 := by
  cases q with
  | read z next =>
    change z.Engine at d
    change z.Priced u d at hd
    change z.Device j at b
    change b.Valid P label at h
    exact h.inventory hd hb (Reader.build_fits b.deck.face B s) m
  | _ => exact Reader.Inventory.zero _ _

namespace ClockProgram.Fitted
variable {C : ClockProgram p a c} {U : C.Engines} {E : C.Devices j}
  {lab : V ↪ Word (Nat.clog 2 (Fintype.card V))}
  (h : C.Fitted P lab E) (hd : C.Priced U) (hb : B.Supplies O P)

theorem inventory (y : Work V a) :
    Reader.Inventory l (Flat.debit (h.oracle hd hb y)) (h.counts hd hb y) :=
  (C.code y.1).inventory hb _ (hd y.1) _ (h y.1) y.2

def auditRun (k : ℕ) (y : Work V a) :=
  Flat.tally (h.oracle hd hb) (h.counts hd hb) k y

theorem audit_project (k : ℕ) (y : Work V a) :
    (h.auditRun hd hb k y).send (fun z => (z.1,z.2.1)) =
      Flat.assess (h.oracle hd hb) (h.calls hd hb) k y :=
  Flat.tally_project _ (h.counts hd hb) Prod.fst rfl (fun _ _ => rfl) k y

theorem audit_inventory (k : ℕ) (y : Work V a) :
    ∀ z ∈ (h.auditRun hd hb k y).support, Reader.Inventory l z.2 z.1.2 :=
  Flat.tally_closed (R := Reader.Inventory l) (.zero l 0) (fun _ _ _ _ => .add)
    (h.inventory hd hb) k y

end ClockProgram.Fitted
end Forest
end PathPrinting
