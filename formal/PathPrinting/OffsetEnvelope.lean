module

public import PathPrinting.OffsetWidth
public import PathPrinting.OffsetSample
public import PathPrinting.AccessWidth
public import PathPrinting.CutBound

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Beam
open Physical Slots Schedule

/-- Parameters read from the issued operation. The binary clock is
specified by its exponent index, not by an arbitrary real number. -/
structure Setting where
  i : ℕ
  a : ℕ
  q : ℕ
  deleted : ℕ

namespace Setting
variable (s : Setting)

def J := tick s.i

theorem valid : 2 ≤ s.J := tick_ge _

def Within (z : Bounds) :=
  s.i ≤ 128*z.N ∧ s.a ≤ 128*z.N ∧ s.q ≤ 5*z.N ∧ s.deleted ≤ z.depth

def bill := Ripple.total (precisionBits s.J s.a) (precisionStages s.J s.a)
  (engine s.valid s.a).val.cost

def localCost := s.bill.writes + s.bill.hadamards + s.bill.toggles

theorem wired {V A : Type} {p d r l : ℕ} (H : Head V p d)
    (B : Adapter V A p r l) (O : A → Word r) (x : V) (m : Tape s.J s.a) :
    ((engine s.valid s.a).val.wired le_rfl (H.step B O x) m).2.1 = s.bill :=
  ((engine s.valid s.a).val.wired_cost le_rfl _ m).2

theorem bill_turns : s.bill.turns = steps s.J s.a := by
  rw [steps,Comparison.walk_steps]
  rfl

def tariff (N : ℕ) := 10^10*(30*N)^5 + 8500*(30*N)^2

/-- Keep the physical bus and reply scratch explicit. A wide label or a long
reverse scan must be paid for even when the comparison itself is small. -/
def Fits (N u p r l : ℕ) :=
  Fintype.card (Tape s.J s.a) ≤ 2^(938*(30*N)) ∧
  Fintype.card (Floor s.J s.a (u+1+(p+s.q)) r l) ≤
    2^(131*(30*N) + 2*(u+1+(p+s.q)) + r*(l+1)) ∧
  s.localCost ≤ tariff N

theorem fits {N : ℕ} (hN : 1 ≤ N) (hs : steps s.J s.a < 2^(830*N))
    (ha : s.a ≤ 128*N) (u p r l : ℕ) : s.Fits N u p r l := by
  obtain ⟨hk,hb⟩ := precision_cap hs ha
  have hl : 20 ≤ 30*N := by omega
  have hb' : precisionBits s.J s.a ≤ 33*(30*N) := by omega
  have hk' : precisionStages s.J s.a ≤ 32*(30*N) := by omega
  obtain ⟨ht,hc⟩ := Bits.log_cost hl hb' hk'
  have hg := (Ripple.register_bounds hl hb' hk' (I := Unit)
    (by simpa using Nat.one_le_pow (27*(30*N)) 2 (by decide)) (engine s.valid s.a).val.cost).2
  refine ⟨?_,?_,?_⟩
  · rw [tape_card]
    exact Nat.pow_le_pow_right (by decide) ht
  · rw [floor_card,bay_card,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold Ripple.bits; omega)
  · rw [localCost,add_assoc]
    exact Nat.add_le_add ((engine s.valid s.a).property.cost_le.trans hc) hg

/-- Structural bounds apply before a guard is evaluated, even to a
command that cannot be issued because its price exceeds the deadline. -/
theorem Within.stages {s : Setting} {z : Bounds} (hs : s.Within z) (hn : 1 ≤ z.N) :
    precisionStages s.J s.a ≤ 260*z.N := by
  obtain ⟨hi,ha,_⟩ := hs
  apply Nat.clog_le_of_le_pow
  calc
    s.J * (s.a+2) ≤ 2^(s.i+1) * 2^(s.a+2) :=
      Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ ≤ 2^(260*z.N) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Within.fit {s : Setting} {z : Bounds} (hs : s.Within z) (hn : 1 ≤ z.N)
    (u p r l : ℕ) : s.Fits z.N u p r l := by
  have ht := hs.stages hn
  have h : 2^(precisionStages s.J s.a) ≤ 2^(830*z.N) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  apply s.fits hn _ hs.2.1
  rw [steps,Comparison.walk_steps]
  have hp : 0 < 2^(830*z.N) := by positivity
  omega

end Setting

inductive Action
  | walk (s : Setting)
  | flip
  | verify

variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : ℕ} (P : Ports G p) {z : Bounds}

def settingOf : ∀ X μ w, (Menu P z).Item X μ w → Action
  | _,_,_,.inl ⟨.probe C _ _ _ _ q i,t⟩ => .walk ⟨i.1,C.bits,q,t.cuts.edges.length⟩
  | _,_,_,.inl ⟨.edge C _ _ _ _ q i,t⟩ => .walk ⟨i,C.bits,q,t.cuts.edges.length⟩
  | _,_,_,.inl ⟨.flip,_⟩ => .flip
  | _,_,_,.inr (.sample _ C _ _ _ _ q t) => .walk ⟨C.i,C.P.bits,q,t.cuts.edges.length⟩
  | _,_,_,.inr (.verify _ _) => .verify

def Priced (z : Bounds) (w : ℕ) : Action → Prop
  | .walk s => steps s.J s.a = w ∧ s.Within z
  | .flip | .verify => w = 1

theorem setting_price {X μ w} (op : (Menu P z).Item X μ w) :
    Priced z w (settingOf P X μ w op) := by
  rcases op with ⟨(⟨C,D,hd,x,y,q,i⟩|⟨C,D,hd,x,y,q,i⟩|_),t⟩ | (⟨D,C,hc,x,y,hne,q,t⟩|⟨x,i⟩)
  · exact ⟨rfl,(Nat.le_of_lt_succ i.1.isLt).trans t.room.2,t.room.1,t.height,t.length⟩
  · exact ⟨rfl,(Nat.le_of_lt_succ i.isLt).trans t.room.2,t.room.1,t.height,t.length⟩
  · rfl
  · exact ⟨rfl,(Nat.le_of_lt_succ C.i.isLt).trans t.room.2,t.room.1,t.height,t.length⟩
  · rfl

def charge (l w : ℕ) : Action → DriverMeter
  | .walk _ => ⟨w,0,1,w*(4*(l+1))+2*(l+1),w*(8*(l+1)+3)+(4*(l+1)+1),0⟩
  | .flip => ⟨0,1,0,0,0,0⟩
  | .verify => ⟨0,0,0,2*(l+1),4*(l+1)+1,1⟩

theorem Bench.charge_eq {A : Type} {l r u : ℕ} {P : Ports G p}
    {B : Adapter V A p r l} {O : A → Word r} (b : Bench P B O u)
    {X μ w} (op : (Menu P z).Item X μ w) :
    (b.issue op).1 = charge l w (settingOf P X μ w op) := by
  rcases op with ⟨(⟨C,D,hd,x,y,q,i⟩|⟨C,D,hd,x,y,q,i⟩|_),t⟩ | (⟨D,C,hc,x,y,hne,q,t⟩|⟨x,i⟩)
  all_goals simp [issue,read_eq,jack_eq _ b.supplied,charge,settingOf]

end PathPrinting.Electrical.Beam
