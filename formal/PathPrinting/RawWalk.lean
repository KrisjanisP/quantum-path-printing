module

public import PathPrinting.AccessWire
public import PathPrinting.EndRead
public import PathPrinting.QuietSlots
public import PathPrinting.SlotSerial

@[expose] public section
noncomputable section
namespace PathPrinting

namespace Physical

inductive Head (V : Type) (p d : ℕ) where
  | idle
  | live {q : ℕ} (enc : V × Loc p q ↪ Word d) (T : Set V)
      (pin : Word d → Bool) (retain : V → V → Bool)

variable {V A I : Type} {p d r l : ℕ}

def Head.step (B : Adapter V A p r l) (O : A → Word r) (s : V) :
    Head V p d → Field d r l →L[ℝ] Field d r l
  | .idle => 1
  | .live enc T pin retain => B.rotate O enc s retain T pin

def Head.emit (B : Adapter V A p r l) (O : A → Word r) (s : V) :
    Head V p d → Word d → Option (Sym2 V)
  | .idle => fun _ => none
  | .live enc _ _ retain => B.inspect O enc s retain

def Head.Uses (retain : V → V → Bool) (test : V → Bool) : Head V p d → Prop
  | .idle => True
  | .live _ T _ keep => keep = retain ∧ T = {x | test x = true}

structure Deck (V I : Type) (p : ℕ) where
  rig : Rig I
  face : Head V p rig.width

def Deck.slot (D : Deck V I p) (r l : ℕ) :=
  (clean D.rig.code).trans (ready D.rig.width r l)

end Physical

namespace Forest.WalkReadout
open Physical
open scoped GraphFlow
variable {V X A : Type} [Fintype V] {G : SimpleGraph V} {u p r l : ℕ}
  (L : WalkReadout V X)

/-- Structural record of the chosen bus and local predicates. In the
live case a single edge filter is used by both the walk and the readout. -/
def Installed (P : Ports G p) (label : V ↪ Word u) (D : Deck V L.Slot p) :=
  (∃ (q : ℕ) (e : Wiring L.layout p q) (b : PinProgram (u+1+(p+q)))
      (keep : V → V → Bool),
    L.h = 2^q ∧ L.G ≤ G ∧ P.Fits e ∧
      L.layout.Valid (fun _ => (2:ℝ)^p) (2^q) ∧ Adapter.Keeps G L.G keep ∧
      let enc := bus label p q
      D = ⟨⟨_,e.address enc,b,P.walk L.G L.target L.pin enc⟩,
        .live enc L.target (pinTest L.pin enc) keep⟩) ∨
  (L.Frozen ∧ D.rig.step = 1 ∧ D.face = .idle)

variable {L} {P : Ports G p} {label : V ↪ Word u}
  {R : Rig L.Slot} {D : Deck V L.Slot p}

theorem Correct.install (h : L.Correct P label R) (keep : V → V → Bool) (test : V → Bool)
    (hk : Adapter.Keeps G L.G keep) (ht : {x | test x = true} = L.target) :
    ∃ D : Deck V L.Slot p, D.rig = R ∧ L.Installed P label D ∧ D.face.Uses keep test := by
  rcases h.assembled with ⟨q,e,b,hq,hg,he,hv,rfl⟩ | ⟨hf,hr⟩
  · let enc := bus label p q
    refine ⟨⟨_,.live enc {x | test x = true} (pinTest L.pin enc) keep⟩,rfl,
      Or.inl ⟨q,e,b,keep,hq,hg,he,hv,hk,?_⟩,rfl,rfl⟩
    rw [ht]
  · exact ⟨⟨R,.idle⟩,rfl,Or.inr ⟨hf,hr,rfl⟩,trivial⟩

namespace Installed
variable (h : L.Installed P label D) {B : Adapter V A p r l} {O : A → Word r}
  (hb : B.Supplies O P) (s : V)

include h in
theorem norm (B : Adapter V A p r l) (O : A → Word r) (s : V)
    (x : Field D.rig.width r l) : ‖D.face.step B O s x‖ = ‖x‖ := by
  rcases h with ⟨q,e,b,keep,_,_,_,hv,_,rfl⟩ | ⟨_,_,hi⟩
  · exact B.rotate_norm O _ _ _ _ _ e hv x
  · rw [hi]
    rfl

include h hb in
theorem step (x : State D.rig.width) :
    D.face.step B O s (place (ready D.rig.width r l) x) =
      place (ready D.rig.width r l) (D.rig.step x) := by
  rcases h with ⟨q,e,b,keep,_,_,_,_,hk,rfl⟩ | ⟨_,hr,hi⟩
  · exact hb.rotate (bus label p q) s L.target (pinTest L.pin _) hk x
  · rw [hr,hi]
    rfl

include h hb in
theorem emit (J : ℕ) (a : L.Aux J) (i : L.Slot) (hn : L.state J a i ≠ 0) :
    D.face.emit B O s (D.rig.code i) = L.token i := by
  rcases h with ⟨q,e,b,keep,_,hg,he,_,hk,rfl⟩ | ⟨hf,_,hi⟩
  · exact hb.inspect (bus label p q) s hk he hg (Search.net_ok L.G) i
  · rw [hi,L.frozen_token hf J a i hn]
    rfl

end Installed
end Forest.WalkReadout
end PathPrinting
