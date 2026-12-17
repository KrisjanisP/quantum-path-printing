module

public import PathPrinting.PortMeasure
public import PathPrinting.PortScript
public import PathPrinting.PortMask

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Physical SimpleGraph Forest Slots Schedule
open scoped GraphFlow

namespace Socket
variable {V A : Type} [Fintype V] {G D : SimpleGraph V} {p q l r d : ℕ}
  {C : Dial V} {x y : V} {H : ℕ}
  {P : Ports G p} {e : Wiring (Balls.pair D C.c x y H) p q}
  {B : Adapter V A p r l} {O : A → Word r}
  {keep : V → V → Bool} (hd : D ≤ G) (hf : P.Fits e)
  (hb : B.Supplies O P) (hk : Adapter.Keeps G D keep)
  (enc : V × Loc p q ↪ Word d) (fallback : V) (home : A)

include hd hf hb hk in
theorem packet_eq (i : Locations D C x y H) :
    (B.scanPorts O enc fallback keep home).2 (e.address enc i) =
      Contact.expected D P.atPort i := by
  rw [B.scanPorts_eq]
  refine (hb.inspectPorts enc fallback hk hf hd (Search.net_ok D) i).trans ?_
  rcases i with _|u|_ <;> rfl

/-- The decoder and its script counts. `Socket.logged` below the
measurement interface also records a fetch on nonblank outcomes. -/
def terminalRun (C : Dial V) (x y : V) (H : ℕ)
    (e : Wiring (Balls.pair D C.c x y H) p q) (B : Adapter V A p r l) (O : A → Word r)
    (keep : V → V → Bool) (enc : V × Loc p q ↪ Word d) (fallback : V) (home : A)
    (ok : ∀ i z, (B.scanPorts O enc fallback keep home).2 (e.address enc i) = some z →
      D.Adj z.1.1 z.2.1) :=
  let t := B.scanPorts O enc fallback keep home
  (t.1,C.terminal D x y H (fun i => Contact.decode D (t.2 (e.address enc i)) (ok i)))

include hd hf hb hk in
theorem wired :
    ∃ ok, let z := terminalRun C x y H e B O keep enc fallback home ok
          z.1 = (2*(l+1),4*(l+1)+1) ∧
          z.2.Realizes (tick C.i) ((ports P).feed D C x y H) (steps (tick C.i) C.P.bits) := by
  have hr := packet_eq (C := C) hd hf hb hk enc fallback home
  refine ⟨fun i z he => Contact.live _ i z ((hr i).symm.trans he),?_,?_⟩
  · exact congrArg Prod.fst (B.scanPorts_eq O enc fallback keep home)
  · apply (ports P).realizes hd C x y H
    intro i
    rw [receive_eq]
    exact Contact.decode_eq _ i (hr i) _

/-- A physical wiring is available for distinct pins at exactly the
power-of-two capacity, at every dyadic measurement height. -/
theorem wiring (P : Ports G p) (hd : D ≤ G) (hc : C.c = fun _ => 2^p)
    (hp : ∀ v, Forest.ports G v ≤ 2^p) (hne : x ≠ y) (q : ℕ) :
    ∃ e : Wiring (Balls.pair D C.c x y (2^q)) p q, P.Fits e := by
  apply P.wiring hd (Search.net_ok D)
  · change Function.Injective (fun i : Bool => if i then x else y)
    intro a b
    cases a <;> cases b <;> simp [hne,hne.symm]
  · rw [hc]
    simpa only [Balls.pair,Nat.cast_pow,Nat.cast_ofNat] using
      terminal_valid hd x y hne (fun _ => 2^p) (fun _ => one_le_pow₀ (by decide)) hp
        (2^q) (one_le_pow₀ (by decide))

end Socket
end PathPrinting.Electrical
