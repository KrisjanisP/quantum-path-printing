module

public import PathPrinting.IndexScript
public import PathPrinting.MaskTable

@[expose] public section
namespace PathPrinting.Forest
open Physical
open scoped GraphFlow

variable {n a j d D : ℕ}

structure BusView (n u j d : ℕ) where
  panel : Panel n u j d
  keep : Fin n → Fin n → Bool
  mark : Fin n → Bool

def busWidth (N a : ℕ) := 1 + 2*(1+Nat.clog 2 N) + maskWidth N a

/-- No input graph, route, address decoder or lookup table is supplied
to the interpreter. The scale and the register dimensions are parameters.
Malformed fields have the total fallback of the field codecs. -/
def interpretBus {N T : ℕ} (h : n ≤ 2^Nat.clog 2 N) (hn : 0 < n)
    (ht : T ≤ 8*N) (ha : a+22 ≤ Nat.clog 2 N) (j d : ℕ)
    (b : Word (busWidth N a)) : BusView n (Nat.clog 2 N) j d :=
  let w := (SeedWalk.joinDigits (1+2*(1+Nat.clog 2 N)) (maskWidth N a)).symm b
  ⟨(Panel.codec h hn j d).get w.1,
    fun x y => maskKeep ht ha w.2 (Fin.castLE h x) (Fin.castLE h y),
    fun x => maskMark ht ha w.2 j (Fin.castLE h x)⟩

namespace BusView
variable {u : ℕ} (R : BusView n u j d) (h : n ≤ 2^u)
  {A : Type} [DecidableEq A] {r l : ℕ} (B : Adapter (Fin n) A j r l) (s : Fin n)

def face := R.panel.face h R.keep R.mark

def reader := R.panel.reader h B s R.keep

def decode := R.panel.decode h B s R.keep

/-- The same word works for every oracle. Equality is of the programs
themselves, so it also preserves the two counters in `Script.run`. -/
theorem scripts {H : Physical.Head (Fin n) j d} (he : R.face h = H) (O : A → Word r) :
    R.reader h B s = Reader.build H B s ∧
      R.decode h B s O = (Reader.build H B s).decode H O := by
  subst H
  exact ⟨R.panel.reader_eq h B s R.keep R.mark,R.panel.decode_eq h B s R.keep R.mark O⟩

end BusView

noncomputable section
variable {S X : Type} {G : SimpleGraph (Fin n)} {s t : Fin n} {p : G.Walk s t}
  {w : ℕ} {T : Option ℕ} {μ : PMF X} {P : Ports G j}

theorem WalkReadout.Installed.panel {L : WalkReadout (Fin n) X} {b : Deck (Fin n) L.Slot j}
    {u : ℕ} {h : n ≤ 2^u} (hb : L.Installed P (indexLabel h) b)
    (hi : Fintype.card L.A ≤ 2) {k : Fin n → Fin n → Bool} {m : Fin n → Bool}
    (hm : b.face.Uses k m) :
    ∃ R : Panel n u j b.rig.width, R.face h k m = b.face := by
  rcases hb with ⟨q,e,f,keep,_,_,_,_,_,rfl⟩ | ⟨_,_,he⟩
  · obtain ⟨pins,hpins⟩ := busPin_eq h j q L.pin hi
    change keep = k ∧ L.target = {x | m x = true} at hm
    refine ⟨.live q pins,?_⟩
    simp only [Panel.face,hpins,hm.1,hm.2]
  · exact ⟨.idle,he.symm⟩

abbrev InputWord (n a : ℕ) := Word (busWidth (Fintype.card (Fin n)) a)

def ClockCommand.Numbered (ht : T.getD 0 ≤ 8*Fintype.card (Fin n))
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card (Fin n))) (b : InputWord n a) :
    (q : ClockCommand p a (fun _ => slotCapacity D) T S) → q.ModuleAt (Nat.clog 2 D) → Prop
  | .read _ _, f =>
    let R := interpretBus (naming n) (Nat.zero_lt_of_lt s.isLt) ht ha
      (Nat.clog 2 D) f.deck.rig.width b
    R.face (naming n) = f.deck.face
  | _, _ => True

theorem ClockCommand.Installed.numbered {q : ClockCommand p a (fun _ => slotCapacity D) T S}
    {P : Ports G (Nat.clog 2 D)} {b : q.ModuleAt (Nat.clog 2 D)}
    (h : q.Installed P (indexLabel (naming n)) b)
    (ht : T.getD 0 ≤ 8*Fintype.card (Fin n))
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card (Fin n))) :
    ∃ x, q.Numbered ht ha x b := by
  cases q with
  | read z next =>
    change z.Device (Nat.clog 2 D) at b
    change b.Valid P (indexLabel (naming n)) at h
    obtain ⟨R,hR⟩ := h.face.panel (z.small ht ha).2.1 h.masks
    let C := Panel.codec (naming n) (Nat.zero_lt_of_lt s.isLt) (Nat.clog 2 D) b.deck.rig.width
    refine ⟨SeedWalk.joinDigits _ _ (C.put R,z.maskWord ht ha),?_⟩
    obtain ⟨he,hv⟩ := z.maskWord_eq ht ha
    rw [naming_eq] at he hv
    simp only [Numbered,interpretBus,BusView.face,Equiv.symm_apply_apply,C,FieldCodec.get_put]
    exact (congrArg₂ (Panel.face (naming n) · · R) he hv).trans hR
  | _ => exact ⟨zero _,trivial⟩

def ClockProgram.Numbered (C : ClockProgram p a (fun _ => slotCapacity D))
    (E : C.Devices (Nat.clog 2 D)) (ha : a+22 ≤ Nat.clog 2 (Fintype.card (Fin n))) :=
  let N := Fintype.card (Fin n)
  busWidth N a ≤ (accessWidth (a+5)+3)*Nat.clog 2 N ∧
    ∃ w : Store (Fin n) a → InputWord n a, ∀ x,
      (C.code x).Numbered (storedScale_le C.key x) ha (w x) (E x)

theorem ClockProgram.Fitted.numbered {C : ClockProgram p a (fun _ => slotCapacity D)}
    {E : C.Devices (Nat.clog 2 D)} {P : Ports G (Nat.clog 2 D)}
    (h : C.Fitted P (indexLabel (naming n)) E)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card (Fin n))) : C.Numbered E ha := by
  constructor
  · have hm := maskWidth_le p ha
    unfold busWidth
    rw [Nat.add_mul]
    omega
  · exact Classical.skolem.mp fun x => (h x).numbered _ ha

end
end PathPrinting.Forest
