module

public import PathPrinting.ArborIngress
public import PathPrinting.ArborRawWires
public import PathPrinting.ArborPayload

@[expose] public section
namespace PathPrinting.Physical.Ingress

/-- A filter acts on two read-only vertex words. The caller reverses the
entire list after delivery, so intermediate flags may remain live here. -/
structure Guard (u : ℕ) (G R : Type) where
  gates : List G
  act : Fin (2^u) × Fin (2^u) → G → R → R
  inv : ∀ x g, Function.Involutive (act x g)
  seed : R
  out : R → Bool

variable {n u p q r l : ℕ} {A T Z G R : Type}
  {h : n ≤ 2^u} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout u B} {C : Chip h B T Z}
  (L : Leads P C) (F : Guard u G R)

def Guard.process (v : Fin (2^u) × Fin (2^u)) : R :=
  F.gates.foldl (fun w g => F.act v g w) F.seed

def Guard.Agrees (h : n ≤ 2^u) (keep : Fin n → Fin n → Bool) : Prop :=
  ∀ x y, F.out (F.process (Fin.castLE h x,Fin.castLE h y)) = keep x y

abbrev Tray (Z R : Type) (u p q : ℕ) := Bank u p q × Z × R
abbrev Socket (Z R : Type) (u p q : ℕ) := Selector.Label u p × Tray Z R u p q
abbrev Track (Z R : Type) (u p q r l : ℕ) :=
  Script (Socket Z R u p q) (Word (u+1+(p+q))) r l (u+1+(p+q))

variable (C) (q : ℕ)
local notation "size" => u+1+(p+q)
local notation "label" => joined (indexLabel h) p

def empty : Tray Z R u p q := (blank q (zero _),C.seed (zero _),F.seed)

def ends (u p : ℕ) (x y : Word (1+(u+p))) : Fin (2^u) × Fin (2^u) :=
  ((rawRequest (u := u) (p := p) x).1,(rawRequest (u := u) (p := p) y).1)

def filled (s : Fin n) (x : Word size) (ys : Replies r l) : Tray Z R u p q :=
  let a := packet h p q s x
  let y := flagged label (B.decode (busRequest h p q s x) ys)
  (blank q a,C.seed y,F.process (ends u p a y))

def bitSource (x : Word size) (z : Tray Z R u p q) : Word size :=
  deliver u p q x z.1.2.2 (C.peek z.2.1) (F.out z.2.2)

variable {F}

theorem Guard.Agrees.bitSource_eq {keep : Fin n → Fin n → Bool} (f : F.Agrees h keep)
    (s : Fin n) (x : Word size) (ys : Replies r l) :
    bitSource C F q x (filled C F q s x ys) =
      busDeliver h p q keep x (B.decode (busRequest h p q s x) ys) := by
  simp only [bitSource,filled,blank,C.view]
  refine deliver_eq h p q s keep x _ _ ?_
  intro v i w j hv hw
  rw [hw]
  have hr : busRequest h p q s x = (v,i) := by rw [← request_eq,hv]; rfl
  unfold packet
  rw [hr]
  change F.out (F.process (ends u p (codeWord h p (read h p q x).isSome (v,i))
    (codeWord h p true (w,j)))) = _
  rw [ends,rawRequest_codeWord,rawRequest_codeWord]
  exact f v w

variable {C}

def Leads.readGate (q : ℕ) (R : Type) (g : T) (ys : Replies r l) (w : Tray Z R u p q) :
    Tray Z R u p q :=
  (w.1,L.act w.1.2.2 ys g w.2.1,w.2.2)

theorem Leads.readGate_inv (q : ℕ) (R : Type) (g : T) (ys : Replies r l) :
    Function.Involutive (L.readGate q R g ys) := fun w =>
  Prod.ext rfl (Prod.ext (L.inv _ _ _ w.2.1) rfl)

theorem Leads.readGate_run (s : Fin n) (x : Word size) (ys : Replies r l)
    (z : Z) (t : R) :
    C.code.foldl (fun w g => L.readGate q R g ys w) (blank q (packet h p q s x),z,t) =
      (blank q (packet h p q s x),C.run (busRequest h p q s x) ys z,t) := by
  unfold Chip.run
  generalize C.code = c
  induction c generalizing z with
  | nil => rfl
  | cons g c ih =>
    let b := (read h p q x).isSome
    change c.foldl _ (_,L.act (codeWord h p b (busRequest h p q s x)) ys g z,t) = _
    rw [L.works]
    exact ih _

end PathPrinting.Physical.Ingress
