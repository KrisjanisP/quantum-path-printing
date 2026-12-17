module

public import PathPrinting.ArborGateBank

@[expose] public section
namespace PathPrinting.Physical.LocalBit

set_option synthInstance.maxSize 8192

variable {A M G T Z R : Type} {n u p r l d : ℕ}
  {h : n ≤ 2^u} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout u B} {C : Chip h B T Z} {L : Ingress.Leads P C}

def rackPacket {q : ℕ} (i : Fin (1+(u+p))) : Rack M G u p q d r l :=
  .inr (.inr (.inl (.inr (.inr i))))

def chipView {q : ℕ} : ChipIn u p r l → Source Unit (Rack M G u p q d r l)
  | .inl i => .work (rackPacket i)
  | .inr j => .work (.inl (.inr j))

/-- The decoder reads the parser packet and raw replies, and writes only its own bank. -/
def chipPlace (M G : Type) (u p q d r l : ℕ) :
    Place (ChipIn u p r l) M Unit (Rack M G u p q d r l) :=
  ⟨fun j => .inr (.inr (.inr (.inl j))),
    fun _ _ e => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj e))),
    chipView, by rintro (i | j) k <;> simp [chipView, rackPacket]⟩

private theorem chipPlace_fits {q : ℕ} (e : R ≃ Bits G) (b : Bool)
    (x v : Word d) (ys : Replies r l) (sel : Selector.Label u p)
    (w : Ingress.Bank u p q) (t : R) :
    (chipPlace M G u p q d r l).Fits (chipIn w.2.2 ys) (single b)
      (fun m => glue (bayBank d r l ((x,v),ys))
        (glue (selectBank u p sel) (glue (parseBank u p q w) (glue m (e t))))) := by
  refine ⟨?_, fun _ _ => rfl, ?_⟩
  · rintro (i | (i | ⟨i,j⟩)) z <;> rfl
  · rintro z z' (i | (i | (i | (i | i)))) h
    · rfl
    · rfl
    · rfl
    · exact (h i rfl).elim
    · rfl

def Harness.chipGate [DecidableEq M] (H : Harness L M) (G : Type) (q d : ℕ) (g : T) :
    Gate Unit (Rack M G u p q d r l) :=
  (H.gate g).mount (chipPlace M G u p q d r l)

theorem Harness.chip_act [DecidableEq M] [DecidableEq G] (H : Harness L M)
    (e : R ≃ Bits G) (q : ℕ) (g : T) (b : Bool)
    (z : Attached (Ingress.Socket Z R u p q) (Word d) r l d) :
    (H.chipGate G q d g).act (single b) (rack u p q d r l H.bank e z) =
      rack u p q d r l H.bank e (z.1,z.2.1,L.readGate q R g z.1.2 z.2.2) := by
  rcases z with ⟨⟨⟨x,v⟩,ys⟩,sel,w,a,t⟩
  let pack (m : Bits M) := glue (bayBank d r l ((x,v),ys))
    (glue (selectBank u p sel) (glue (parseBank u p q w) (glue m (e t))))
  exact ((chipPlace_fits e b x v ys sel w t).act (H.gate g) (H.bank a)).trans
    (congrArg pack (H.acts w.2.2 ys g a))

end PathPrinting.Physical.LocalBit
