module

public import PathPrinting.PortWave

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Socket
open Physical SimpleGraph Forest Slots Schedule
open scoped GraphFlow

variable {V A : Type} [Fintype V] {G D : SimpleGraph V} {p q l r d : ℕ}
  {C : Dial V} {x y : V} {H : ℕ}
  {P : Ports G p} {e : Wiring (Balls.pair D C.c x y H) p q}
  {B : Adapter V A p r l} {O : A → Word r} {keep : V → V → Bool}

abbrev Aux (C : Dial V) :=
  Ancillas (precisionBits (tick C.i) C.P.bits) (precisionStages (tick C.i) C.P.bits)

/-- Every measured basis outcome runs the packet reader. Keep its actual
reply on the external log even if the comparison then masks that reply.
The controller receives just the last field. -/
def landing (C : Dial V) (x y : V) (H : ℕ)
    (e : Wiring (Balls.pair D C.c x y H) p q) (B : Adapter V A p r l) (O : A → Word r)
    (keep : V → V → Bool) (enc : V × Loc p q ↪ Word d) (fallback : V) (home : A)
    (ok : ∀ i z, (B.scanPorts O enc fallback keep home).2 (e.address enc i) = some z →
      D.Adj z.1.1 z.2.1) (u : Aux C × Locations D C x y H) :
    (ℕ × ℕ) × Option (Contact V (Fin (2^p))) × Option (Stamped D (Fin (2^p))) := by
  let t := B.scanPorts O enc fallback keep home
  let ans := t.2 (e.address enc u.2)
  exact (t.1,ans,onBlank (zeroAncillas _ _) id none (u.1,Contact.decode D ans (ok u.2)))

def Recorded (P : Ports G p) (D : SimpleGraph V) (C : Dial V) (x y : V) (H : ℕ)
    (e : Wiring (Balls.pair D C.c x y H) p q) (B : Adapter V A p r l) (O : A → Word r)
    (keep : V → V → Bool) (enc : V × Loc p q ↪ Word d) (fallback : V) (home : A) :=
  ∃ ok, let L := (terminalRun C x y H e B O keep enc fallback home ok).2
        let run := landing C x y H e B O keep enc fallback home ok
        L.Realizes (tick C.i) ((ports P).feed D C x y H) (steps (tick C.i) C.P.bits) ∧
        (∀ u, (run u).1 = (2*(l+1),4*(l+1)+1) ∧
          (run u).2.1 = Contact.expected D P.atPort u.2 ∧
          (u.1 ≠ zeroAncillas _ _ → (run u).2.2 = none)) ∧
        Born (L.state (tick C.i)) (fun u => (run u).2.2) ((ports P).feed D C x y H)

theorem logged (hd : D ≤ G) (hf : P.Fits e)
    (hb : B.Supplies O P) (hk : Adapter.Keeps G D keep)
    (enc : V × Loc p q ↪ Word d) (fallback : V) (home : A) :
    Recorded P D C x y H e B O keep enc fallback home := by
  obtain ⟨ok,hc,hr⟩ := wired (C := C) hd hf hb hk enc fallback home
  refine ⟨ok,hr,?_,?_⟩
  · intro u
    refine ⟨hc,packet_eq (C := C) hd hf hb hk enc fallback home u.2,?_⟩
    intro hn
    simp only [landing,onBlank,hn,↓reduceIte]
  · exact hr.2.1

end PathPrinting.Electrical.Socket
