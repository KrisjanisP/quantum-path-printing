module

public import PathPrinting.OffsetDevice

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Beam
open Physical Slots Forest
open scoped GraphFlow

variable {V A X : Type} {p q d r l J a : ℕ} {G D : SimpleGraph V} {P : Ports G p}
  {B : Adapter V A p r l} {O : A → Word r} {retain : V → V → Bool}
  (enc : V × Loc p q ↪ Word d) (x : V)

/-- This is the terminal batch, including the home address and the two
actual script counters, before the comparison flags are read. -/
def scan (B : Adapter V A p r l) (O : A → Word r) (retain : V → V → Bool) :=
  B.scanPorts O enc x retain (B.first (x,0))

theorem scan_count (B : Adapter V A p r l) (O : A → Word r) (retain : V → V → Bool) :
    (scan enc x B O retain).1 = (2*(l+1),4*(l+1)+1) := by
  rw [scan,B.scanPorts_eq]

variable [Fintype V] {x y : V}
  {e : Wiring (Balls.pair D (fun _ => 2^p) x y (2^q)) p q}
  {hp : 2 ≤ 2^p} (hf : P.OffsetFits e (pairOffset q hp))
  (hd : D ≤ G) (hb : B.Supplies O P) (hk : Adapter.Keeps G D retain)

include hf hd hb hk in
theorem scan_eq (i : (PairLaw D p q x y false 0).Slot) :
    (scan enc x B O retain).2 (e.address enc i) = Contact.expected D P.atPort i := by
  rw [scan,B.scanPorts_eq]
  refine (hb.inspectOffset enc x hk hf hd (Search.net_ok D) i).trans ?_
  rcases i with _|u|_ <;> rfl

include hf hd hb hk in
/-- Even a word outside the bus cannot produce a spurious edge.
This proof supplies the subtype witness without an extra adjacency test. -/
theorem scan_live (w : Word d) (z : Contact V (Fin (2^p)))
    (hz : (scan enc x B O retain).2 w = some z) : D.Adj z.1.1 z.2.1 := by
  classical
  by_cases hw : ∃ t, enc t = w
  · obtain ⟨t,rfl⟩ := hw
    obtain ⟨i,rfl⟩ := e.index.surjective t
    exact Contact.live P.atPort i z ((scan_eq enc hf hd hb hk i).symm.trans hz)
  · rw [scan,B.scanPorts_eq] at hz
    change B.inspectPorts O enc x retain w = some z at hz
    rw [Adapter.inspectPorts,hb.query enc x hk] at hz
    change packet enc w (xorWord (zero d) (P.reciprocal D enc w)) = some z at hz
    simp [xor_empty,Ports.reciprocal,Function.extend_apply' _ _ _ hw,packet] at hz

abbrev Post (D : SimpleGraph V) (p : ℕ) (X : Type) := Option (Stamped D (Fin (2^p))) → X

def report (D : SimpleGraph V) (read : Word d → Option (Contact V (Fin (2^p))))
    (ok : ∀ w z, read w = some z → D.Adj z.1.1 z.2.1)
    (post : Post D p X) (null : X) (t : Floor J a d r l) :
    Option (Contact V (Fin (2^p))) × X :=
  let aux := (t.2.2.1,t.2.2.2.1.1)
  let w := t.2.2.2.2.1.1
  let packet := read w
  (packet,onBlank (zeroAncillas _ _) post null (aux,Contact.decode D packet (ok w)))

omit [Fintype V] in
theorem masked (read : Word d → Option (Contact V (Fin (2^p))))
    (ok : ∀ w z, read w = some z → D.Adj z.1.1 z.2.1)
    (post : Post D p X) (null : X) (t : Floor J a d r l)
    (h : (t.2.2.1,t.2.2.2.1.1) ≠ zeroAncillas _ _) :
    report D read ok post null t = (read t.2.2.2.2.1.1,null) := by
  simp only [report,onBlank,h,↓reduceIte]

def expected (P : Ports G p) (D : SimpleGraph V) {Z : Type} (post : Post D p X)
    (i : Idx Bool D.edgeSet Z) : X :=
  post ((edgeTag _ _ _ i).map (Stamped.tag P.atPort))

include hf hd hb hk in
theorem report_eq (post : Post D p X) (null : X) {neg : Bool}
    (i : (PairLaw D p q x y neg a).Basis J) :
    report D (scan enc x B O retain).2 (scan_live enc hf hd hb hk) post null
      (framed (precisionBits J a) (precisionStages J a) (Physical.loaded r l (e.address enc)) i) =
        (Contact.expected D P.atPort i.2,
          onBlank (zeroAncillas _ _) (expected P D post) null i) := by
  have hs := scan_eq enc hf hd hb hk i.2
  refine Prod.ext hs ?_
  change onBlank (zeroAncillas _ _) post null
    (i.1,Contact.decode D _ (scan_live enc hf hd hb hk (e.address enc i.2))) = _
  have he := Contact.decode_eq (D := D) P.atPort i.2 hs
    (scan_live enc hf hd hb hk (e.address enc i.2))
  simp only [onBlank,expected]
  split
  · exact congrArg post he
  · rfl

end PathPrinting.Electrical.Beam
