module

public import PathPrinting.ArborGateBank
public import PathPrinting.ArborAccessing

@[expose] public section
namespace PathPrinting.Physical.LocalBit

set_option synthInstance.maxSize 4096

variable {A M G T Z R : Type} {n u p q d r l : ℕ}
  {h : n ≤ 2^u} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout u B} {C : Chip h B T Z} {L : Ingress.Leads P C}

/-- Selector gates write only their own bank and read the raw packet and lead word. -/
def loadPlace (M G : Type) (u p q d r l : ℕ) :
    Place (Fin (1+(u+p)) ⊕ Fin r) (SelectRail u p) Unit (Rack M G u p q d r l) :=
  ⟨fun j => .inr (.inl j), fun _ _ e => Sum.inl.inj (Sum.inr.inj e),
   (fun
     | .inl i => .work (.inr (.inr (.inl (.inr (.inr i)))))
     | .inr i => .work (.inl (.inr (.inl i)))),
   by rintro (i | i) j <;> simp⟩

private theorem loadPlace_fits (x v : Word d) (ys : Replies r l)
    (pr : Selector.Label (p+q) 0) (em : Emit.Label u p) (w : Word (1+(u+p)))
    (a : Bits M) (t : Bits G) (b : Bool) :
    (loadPlace M G u p q d r l).Fits (glue w ys.1) (single b)
      (fun z => glue (bayBank d r l ((x,v),ys))
        (glue z (glue (parseBank u p q (pr,em,w)) (glue a t)))) := by
  refine ⟨?_, fun _ _ => rfl, ?_⟩
  · rintro (i | i) z <;> rfl
  · rintro z z' (j | (j | j)) hj
    · rfl
    · exact (hj j rfl).elim
    · rfl

def loadGate (M G : Type) (q d : ℕ) (home : Word (u+p))
    (v : SelectIn u p → Link (Fin (1+(u+p)) ⊕ Fin r)) (g : Selector.Gate u p) :
    Gate Unit (Rack M G u p q d r l) :=
  ((selectGate home g).link v).mount (loadPlace M G u p q d r l)

def loadTap (M G : Type) (q d n : ℕ) (home : Word (u+p))
    (v : SelectIn u p → Link (Fin (1+(u+p)) ⊕ Fin r)) (i : Option (Fin l)) :
    Deck (Rack M G u p q d r l) l :=
  let t := Deck.bits ((Selector.program u p n).map (loadGate M G q d home v))
  t ++ [.inr i] ++ t

variable [DecidableEq M]

def Harness.loadDeck (H : Harness L M) (G : Type) (s : Fin n) (q : ℕ) :
    Deck (Rack M G u p q (u+1+(p+q)) r l) l :=
  let home := P.address (B.first (s,0))
  loadTap M G q _ n home H.view.first none ++
    (List.finRange l).flatMap (fun i => loadTap M G q _ n home (H.view.rest i) (some i))

variable [DecidableEq G]

private theorem loadSwitch_script (e : Z ≃ Bits M) (f : R ≃ Bits G) (home : Word (u+p))
    (v : SelectIn u p → Link (Fin (1+(u+p)) ⊕ Fin r))
    (read : Tape (Word d × Ingress.Tray Z R u p q) r l d → Selector.Input u p)
    (hr : ∀ x, linked v (glue x.1.1.2.1.2.2 x.2.1) = selectIn (read x))
    (c : Selector.Code u p) :
    Deck.script (Script.bundle.symm.trans (rack u p q d r l e f))
      (Deck.bits (c.map (loadGate M G q d home v))) = Selector.switches home read c := by
  unfold Selector.switches
  apply Deck.compile
  rintro g b ⟨⟨⟨⟨x, ⟨⟨pr, em, w⟩, a, t⟩⟩, v'⟩, ys⟩, z⟩
  let pack := fun k : Bits (SelectRail u p) => glue (bayBank d r l ((x,v'),ys))
    (glue k (glue (parseBank u p q (pr,em,w)) (glue (e a) (f t))))
  let tape : Tape (Word d × Ingress.Tray Z R u p q) r l d := (((x,(pr,em,w),a,t),v'),ys)
  change (loadGate M G q d home v g).act (single b) (pack (selectBank u p z)) =
    pack (selectBank u p (g.act home (read tape) z))
  refine ((loadPlace_fits x v' ys pr em w (e a) (f t) b).act _ _).trans (congrArg pack ?_)
  rw [Gate.link_act, show linked v (glue w ys.1) = selectIn (read tape) from hr tape]
  exact select_act home (read tape) g z

private theorem loadTap_script (e : Z ≃ Bits M) (f : R ≃ Bits G) (n : ℕ) (home : Word (u+p))
    (v : SelectIn u p → Link (Fin (1+(u+p)) ⊕ Fin r))
    (read : Tape (Word d × Ingress.Tray Z R u p q) r l d → Selector.Input u p)
    (hr : ∀ x, linked v (glue x.1.1.2.1.2.2 x.2.1) = selectIn (read x))
    (i : Option (Fin l)) :
    Deck.script (Script.bundle.symm.trans (rack u p q d r l e f))
      (loadTap M G q d n home v i) = Selector.tap n home read i := by
  rw [loadTap, Selector.tap, Deck.append, Deck.append, loadSwitch_script e f home v read hr]
  rfl

theorem Harness.load_script (H : Harness L M) (f : R ≃ Bits G) (s : Fin n) (q : ℕ) :
    Deck.script (rack u p q (u+1+(p+q)) r l H.bank f) (H.loadDeck G s q) =
      ((L.bindWires q R).load n (P.address (B.first (s,0)))).stow := by
  rw [Deck.stow]
  apply congrArg Script.stow
  let home := P.address (B.first (s,0))
  let e := Script.bundle.symm.trans (rack u p q (u+1+(p+q)) r l H.bank f)
  have hs (is : List (Fin l)) :
      Deck.script e (is.flatMap (fun i => loadTap M G q _ n home (H.view.rest i) (some i))) =
        (L.bindWires q R).sweep n home is := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons, Deck.append, ih, Selector.Wiring.sweep]
      rw [loadTap_script H.bank f n home (H.view.rest i)
        (fun x => (L.bindWires q R).rest x.1.1 x.2.1 i)
        (fun x => H.view.rest_eq i x.1.1.2.1.2.2 x.2.1)]
  change Deck.script e (H.loadDeck G s q) = (L.bindWires q R).load n home
  rw [Harness.loadDeck, Deck.append, hs, Selector.Wiring.load]
  rw [loadTap_script H.bank f n home H.view.first
    (fun x => (L.bindWires q R).first x.1.1)
    (fun x => H.view.first_eq x.1.1.2.1.2.2 x.2.1)]

end PathPrinting.Physical.LocalBit
