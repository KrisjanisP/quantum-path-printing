module

public import PathPrinting.ArborGuardBank
public import PathPrinting.ArborTraySteps
public import PathPrinting.ArborInputLoad
public import PathPrinting.ArborBindInput

@[expose] public section
namespace PathPrinting.Physical.Ingress

variable {n u p r l : ℕ} {A T Z G R : Type}
  {h : n ≤ 2^u} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout u B} {C : Chip h B T Z}
  (L : Leads P C) (F : Guard u G R) (s : Fin n) (q : ℕ)
local notation "size" => u+1+(p+q)
local notation "home" => P.address (B.first (s,0))
local notation "addr" => Selector.Label u p

def parseGate (x : Word size) (g : Gate u p q) (w : Tray Z R u p q) : Tray Z R u p q :=
  (g.act (fields u p q x) (joined (indexLabel h) p (s,0)) w.1,w.2)

theorem parseGate_inv (x : Word size) (g : Gate u p q) :
    Function.Involutive (parseGate (Z := Z) (R := R) (h := h) s q x g) :=
  fun w => Prod.ext (g.inv _ _ w.1) rfl

def parseSteps (h : n ≤ 2^u) (s : Fin n) (p q : ℕ) (Z R : Type) (r l : ℕ) : Track Z R u p q r l :=
  actions (Selector.Label u p) (fun x _ => parseGate (h := h) s q x)
    (fun x _ => parseGate_inv (h := h) s q x) (code u p q n)

def Leads.bindWires (q : ℕ) (R : Type) :
    Selector.Wiring (Word (u+1+(p+q)) × Tray Z R u p q) u p r l :=
  ⟨fun z => L.wires.first z.2.1.2.2,fun z => L.wires.rest z.2.1.2.2⟩

/-- First prepare the numeric packet. All query lanes consume its payload,
including on the branch that selects the default request. -/
def Leads.accessing (R : Type) : Track Z R u p q r l :=
  parseSteps h s p q Z R r l ++ ((L.bindWires q R).load n home).stow

def packed (x : Word size) : Tray Z R u p q :=
  (blank q (packet h p q s x),C.seed (zero _),F.seed)

private theorem parse_fold (x : Word size) (a : Bank u p q) (z : Z × R) (c : Code u p q) :
    c.foldl (fun w g => parseGate (h := h) s q x g w) (a,z) =
      (run (fields u p q x) (joined (indexLabel h) p (s,0)) c a,z) := by
  induction c generalizing a with
  | nil => rfl
  | cons g c ih => exact ih _

variable (O : Selector.Label u p → Word r) (on : Bool)

theorem parseSteps_eval (x v : Word size) (ys : Replies r l) (a : addr) :
    (parseSteps h s p q Z R r l).eval (fun y => O y.1) on (((x,v),ys),a,empty C F q) =
      (((x,v),ys),a,packed (C := C) F s q x) := by
  rw [parseSteps,actions_eval,empty,parse_fold,code_run,Emit.clear_left]
  rfl

noncomputable section
local notation "enc" => bus (indexLabel h) p q

theorem Leads.accessing_eval (x v : Word size) (ys : Replies r l) (a : addr) :
    ∃ t : Replies r l, ∃ w : addr,
      ((P.feed enc s).load n home).eval O on (((x,v),ys),a) = (((x,v),t),w) ∧
      (L.accessing s q R).eval (fun y => O y.1) on (((x,v),ys),a,empty C F q) =
        (((x,v),t),w,packed (C := C) F s q x) := by
  let z := packed (C := C) F s q x
  have hf : (L.bindWires q R).first (x,z) = (P.feed enc s).first x := by
    change L.wires.first (codeWord h p (read h p q x).isSome (busRequest h p q s x)) =
      P.wires.first (Adapter.redirect enc s x)
    rw [L.lead,busRequest_eq]
  have hr : ∀ y i, (L.bindWires q R).rest (x,z) y i = (P.feed enc s).rest x y i := by
    intro y i
    change L.wires.rest (codeWord h p (read h p q x).isSome (busRequest h p q s x)) y i =
      P.wires.rest (Adapter.redirect enc s x) y i
    rw [L.lane,busRequest_eq]
  obtain ⟨t,w,ha,hb⟩ := (P.feed enc s).load_pair (L.bindWires q R) x (x,z) hf hr n home O on v ys a
  refine ⟨t,w,ha,?_⟩
  rw [accessing,Script.eval_append,Equiv.trans_apply,parseSteps_eval,Script.stow_eval,hb]
  rfl

end
end PathPrinting.Physical.Ingress
