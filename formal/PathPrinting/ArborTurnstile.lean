module

public import PathPrinting.ArborAccessing
public import PathPrinting.ArborStamp

@[expose] public section
namespace PathPrinting.Physical.Ingress

variable {n u p r l : ℕ} {A T Z G R : Type}
  {h : n ≤ 2^u} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout u B} {C : Chip h B T Z}
  (L : Leads P C) (F : Guard u G R) (s : Fin n) (q : ℕ)
local notation "size" => u+1+(p+q)
local notation "addr" => Selector.Label u p

def assess (C : Chip h B T Z) (F : Guard u G R) (q : ℕ) (g : G) (w : Tray Z R u p q) :=
  (w.1,w.2.1,F.act (ends u p w.1.2.2 (C.peek w.2.1)) g w.2.2)

theorem assess_inv (g : G) : Function.Involutive (assess C F q g) :=
  fun _ => Prod.ext rfl (Prod.ext rfl (F.inv _ g _))

def Leads.analyze : Track Z R u p q r l :=
  actions addr (fun _ ys g => L.readGate q R g ys) (fun _ ys g => L.readGate_inv q R g ys)
    C.code ++
  actions addr (fun _ _ => assess C F q) (fun _ _ => assess_inv F q) F.gates

def Leads.prepare : Track Z R u p q r l :=
  L.accessing s q R ++ L.analyze F q

/-- In both sectors run the parser, coherent loads, reciprocal decoder and
filter in full. Only the single-bit destination updates use the sector. -/
def Leads.fetch : Track Z R u p q r l :=
  let t := L.prepare F s q
  t ++ stamp addr r l (bitSource C F q) ++ t.inverse

private theorem assess_fold (c : List G) (a : Bank u p q) (z : Z) (w : R) :
    c.foldl (fun w g => assess C F q g w) (a,z,w) =
      (a,z,c.foldl (fun v g => F.act (ends u p a.2.2 (C.peek z)) g v) w) := by
  induction c generalizing w with
  | nil => rfl
  | cons g c ih => exact ih _

variable [Fintype Z] (hc : C.Fits) (O : Selector.Label u p → Word r) (on : Bool)
include hc

theorem Leads.analyze_eval (x v : Word size) (ys : Replies r l) (a : addr) :
    (L.analyze F q).eval (fun y => O y.1) on (((x,v),ys),a,packed (C := C) F s q x) =
      (((x,v),ys),a,filled C F q s x ys) := by
  rw [analyze,Script.eval_append,Equiv.trans_apply,actions_eval,actions_eval,packed,
    L.readGate_run,hc.decode,Emit.clear_left,assess_fold,C.view]
  rfl

noncomputable section
local notation "enc" => bus (indexLabel h) p q
local notation "home" => P.address (B.first (s,0))

theorem Leads.prepare_eval (z : Attached addr (Word size) r l size) :
    (L.prepare F s q).eval (fun y => O y.1) on (z.1,z.2,empty C F q) =
      let v := ((P.feed enc s).load n home).eval O on z
      (v.1,v.2,filled C F q s v.1.1.1 v.1.2) := by
  rcases z with ⟨⟨⟨x,v⟩,ys⟩,a⟩
  obtain ⟨t,w,h₁,h₂⟩ := L.accessing_eval F s q O on x v ys a
  rw [prepare,Script.eval_append,Equiv.trans_apply,h₁,h₂,L.analyze_eval F s q hc]

/-- The proof compares *permutations* on the clean embedding. It allows
dirty raw replies, dirty destinations and arbitrary initial selector states. -/
theorem Leads.fetch_eval {keep : Fin n → Fin n → Bool} (hf : F.Agrees h keep)
    (x : Bay size r l) (a : addr) :
    (L.fetch F s q).eval (fun y => O y.1) on (x,a,empty C F q) =
      let v := (P.fetch enc s keep (B.first (s,0))).eval O on (x,a)
      (v.1,v.2,empty C F q) := by
  refine sandwich ((P.feed enc s).load n home) (L.prepare F s q)
    (Script.free fun b => (B.batch enc s keep b).copy) (stamp addr r l (bitSource C F q))
    O (fun y => O y.1) on (fun z => (z.1,z.2,empty C F q))
    (fun z => (z.1,z.2,filled C F q s z.1.1.1 z.1.2))
    (L.prepare_eval F s q hc O on) ?_ (x,a)
  rintro ⟨⟨⟨y,v⟩,ys⟩,w⟩
  dsimp only
  rw [stamp_eval,hf.bitSource_eq C q,busRequest_eq,busDeliver_eq]
  rfl

end
end PathPrinting.Physical.Ingress
