module

public import PathPrinting.OffsetPins
public import PathPrinting.QueryDevice

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
open Slots
open scoped GraphFlow

/-- Load the address with both the work word and the raw replies cleared. -/
abbrev loaded {I : Type} {d : ℕ} (r l : ℕ) (code : I ↪ Word d) : I ↪ Bay d r l :=
  (clean code).trans (ready d r l)

private theorem place_trans {I K M : Type} [Fintype I] [Fintype K] [Fintype M]
    (e : I ↪ K) (f : K ↪ M) (x : EuclideanSpace ℝ I) :
    place f (place e x) = place (e.trans f) x := by
  exact congrArg (WithLp.toLp 2) (Ripple.inject_trans e f x.ofLp)

namespace Ports.OffsetFits

variable {V A J D : Type} {p q d r l : ℕ} {G F : SimpleGraph V} {P : Ports G p}
  {L : Slots.Layout V J F.edgeSet D} {e : Wiring L p q} {offset : J → Fin (2^(p+q))}

/-- The live raw step agrees with the fitted offset walk on the entire
embedded logical space, not just on the prepared state. -/
theorem active [Fintype V] [Fintype J] [Fintype D]
    (h : P.OffsetFits e offset) (hg : F ≤ G) (ho : GraphFlow.IsOrientation F L.G)
    (T : Set V) (hv : L.Valid (fun _ => (2:ℝ)^p) (2^q)) {α : ℝ} (ha : α ≠ 0)
    {B : Adapter V A p r l} {O : A → Word r} (hb : B.Supplies O P)
    {retain : V → V → Bool} (hk : Adapter.Keeps G F retain)
    (enc : V × Loc p q ↪ Word d) (s : V) (v : Space J F.edgeSet D) :
    Tracks (loaded r l (e.address enc))
      (Reflection.walkCLM (edgeProjector J F.edgeSet D) (L.vertexProjector (2^q) α T))
      ((Head.live enc T (offsetPinTest L.pin offset enc) retain).step B O s) v := by
  left
  intro x
  simp only [loaded, ← place_trans, Head.step,
    hb.rotate enc s T (offsetPinTest L.pin offset enc) hk, h.walk_eq hg ho T hv ha enc]

end Ports.OffsetFits
end PathPrinting.Physical
