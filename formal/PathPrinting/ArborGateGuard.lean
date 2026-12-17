module

public import PathPrinting.ArborGateChip

@[expose] public section
namespace PathPrinting.Physical.LocalBit

set_option synthInstance.maxSize 8192

section
variable {M G : Type} {u p q d r l : ℕ}

def guardView (pin : Fin (1+(u+p)) → M) : Ends u → Source Unit (Rack M G u p q d r l)
  | .inl i => .work (rackPacket (packetVertex p i))
  | .inr i => .work (.inr (.inr (.inr (.inl (pin (packetVertex p i))))))

/-- The two endpoint words are already on the rack. Only the guard bank is writable. -/
def guardPlace (pin : Fin (1+(u+p)) → M) :
    Place (Ends u) G Unit (Rack M G u p q d r l) :=
  ⟨fun j => .inr (.inr (.inr (.inr j))),
    fun _ _ e => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj e))),
    guardView pin, by rintro (i | i) j <;> simp [guardView, rackPacket]⟩

end

variable {A M G T Z : Type} {N n a p q d r l : ℕ}

section
variable {u : ℕ} {h : n ≤ 2^u} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout u B} {C : Chip h B T Z} {L : Ingress.Leads P C}

private theorem guardPlace_fits [DecidableEq M] (H : Harness L M) (b : Bool)
    (x v : Word d) (ys : Replies r l) (sel : Selector.Label u p)
    (w : Ingress.Bank u p q) (z : Z) :
    (guardPlace (G := G) H.pin).Fits (ends (Ingress.ends u p w.2.2 (C.peek z))) (single b)
      (fun t => glue (bayBank d r l ((x,v),ys))
        (glue (selectBank u p sel) (glue (parseBank u p q w) (glue (H.bank z) t)))) := by
  refine ⟨?_, fun _ _ => rfl, ?_⟩
  · rintro (i | i) t
    · exact (Emit.fromSlot_vertex_bit w.2.2 i).symm
    · change H.bank z (H.pin (packetVertex p i)) =
        (Emit.fromSlot (u := u) (p := p) (C.peek z)).vertex.val.testBit i.val
      rw [H.read]
      exact (Emit.fromSlot_vertex_bit (C.peek z) i).symm
  · rintro t t' (i | (i | (i | (i | i)))) h
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (h i rfl).elim

end

variable {h : n ≤ 2^Nat.clog 2 N} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout (Nat.clog 2 N) B} {C : Chip h B T Z} {L : Ingress.Leads P C}

def Harness.screenGate [DecidableEq M] (H : Harness L M) (q d : ℕ)
    (g : Forest.Screen.Gate N a) :
    Gate Unit (Rack M (GuardRail N a) (Nat.clog 2 N) p q d r l) :=
  (guardGate g).mount (guardPlace H.pin)

theorem Harness.screen_act [DecidableEq M] (H : Harness L M)
    (g : Forest.Screen.Gate N a) (b : Bool)
    (z : Attached (Ingress.Socket Z (Forest.Screen.Store N a) (Nat.clog 2 N) p q) (Word d) r l d) :
    (H.screenGate q d g).act (single b) (rack (Nat.clog 2 N) p q d r l H.bank (guardBank N a) z) =
      rack (Nat.clog 2 N) p q d r l H.bank (guardBank N a)
        (z.1,z.2.1,z.2.2.1,z.2.2.2.1,
          g.act (Ingress.ends (Nat.clog 2 N) p z.2.2.1.2.2 (C.peek z.2.2.2.1)) z.2.2.2.2) := by
  rcases z with ⟨⟨⟨x,v⟩,ys⟩,sel,w,z,t⟩
  let pack (s : Bits (GuardRail N a)) := glue (bayBank d r l ((x,v),ys))
    (glue (selectBank (Nat.clog 2 N) p sel) (glue (parseBank (Nat.clog 2 N) p q w) (glue (H.bank z) s)))
  exact ((guardPlace_fits H b x v ys sel w z).act (guardGate g) (guardBank N a t)).trans
    (congrArg pack (guard_act (Ingress.ends (Nat.clog 2 N) p w.2.2 (C.peek z)) g t))

end PathPrinting.Physical.LocalBit
