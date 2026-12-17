module

public import PathPrinting.PhysicalWalk
public import PathPrinting.BallPair

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
open Slots
open scoped GraphFlow

variable {V A D : Type} {p q d : ℕ} {G F : SimpleGraph V}
  {L : Slots.Layout V A F.edgeSet D} {P : Ports G p} {e : Wiring L p q}
  {offset : A → Fin (2^(p+q))}

private def offsetDest (P : Ports G p) (pin : A → V) (offset : A → Fin (2^(p+q)))
    (N : Flow.Net V F.edgeSet) : A ⊕ F.edgeSet × Bool → V × Loc p q
  | .inl a => (pin a,.inr (offset a))
  | .inr i => P.dest q pin N (.inr i)

private theorem offsetDest_injective (P : Ports G p) (pin : A → V)
    (offset : A → Fin (2^(p+q))) (hi : Function.Injective (fun a => (pin a,offset a)))
    (N : Flow.Net V F.edgeSet) (ho : GraphFlow.IsOrientation F N) (hg : F ≤ G) :
    Function.Injective (offsetDest P pin offset N) := by
  rintro (a|i) (b|j) he
  · simp only [offsetDest,Prod.mk.injEq,Sum.inr.injEq] at he
    exact congrArg Sum.inl (hi (Prod.ext he.1 he.2))
  · simp [offsetDest,Ports.dest] at he
  · simp [offsetDest,Ports.dest] at he
  · have h := P.dest_injective q (fun a : Empty => a.elim) (by intro a; cases a) N ho hg
    exact congrArg Sum.inr (Sum.inr.inj (h (a₁ := .inr i) (a₂ := .inr j) he))

theorem Ports.offset_wiring [Fintype V] [Fintype A] [Fintype D]
    (P : Ports G p) (hg : F ≤ G) (ho : GraphFlow.IsOrientation F L.G)
    (offset : A → Fin (2^(p+q))) (hi : Function.Injective (fun a => (L.pin a,offset a)))
    (hv : L.Valid (fun _ => (2:ℝ)^p) (2^q)) :
    ∃ e : Wiring L p q, P.OffsetFits e offset := by
  obtain ⟨e,he⟩ := prescribe hv source
    ⟨offsetDest P L.pin offset L.G,offsetDest_injective P L.pin offset hi L.G ho hg⟩
    (by
      rintro (a|⟨f,b⟩)
      · rfl
      · cases b <;> rfl)
    (by rintro (a|⟨f,b⟩) <;> rfl)
  exact ⟨e,⟨fun a => he (.inl a),fun i => he (.inr i)⟩⟩

/-- `false` uses offset 0 and `true` uses offset 1, even at the same vertex. -/
def pairOffset (q : ℕ) (hp : 2 ≤ 2^p) (a : Bool) : Fin (2^(p+q)) :=
  ⟨a.toNat, (show a.toNat < 2 by cases a <;> decide).trans_le
    (hp.trans (by rw [pow_add]; exact Nat.le_mul_of_pos_right _ (by positivity)))⟩

theorem Ports.pair_valid [Fintype V] (hg : F ≤ G)
    (hp : 2 ≤ 2^p) (hc : ∀ v, Forest.ports G v ≤ 2^p) (x y : V) (q : ℕ) :
    (Balls.pair F (fun _ => 2^p) x y (2^q)).Valid (fun _ => (2:ℝ)^p) (2^q) := by
  have hcap : Balls.Capacity G (fun _ => 2^p) := ⟨fun _ => hp,hc⟩
  have hw : Balls.weight (fun _ : V => 2^p) = fun _ => (2 : ℝ)^p := by
    funext v
    simp [Balls.weight]
  simpa only [hw,Nat.cast_pow,Nat.cast_ofNat] using
    hcap.valid hg x y (H := 2^q) (one_le_pow₀ (by decide))

theorem Ports.pair_offset_wiring [Fintype V] (P : Ports G p) (hg : F ≤ G)
    (hp : 2 ≤ 2^p) (hc : ∀ v, Forest.ports G v ≤ 2^p) (x y : V) (q : ℕ) :
    ∃ e : Wiring (Balls.pair F (fun _ => 2^p) x y (2^q)) p q,
      P.OffsetFits e (pairOffset q hp) := by
  apply P.offset_wiring hg (Forest.Search.net_ok F) (pairOffset q hp) _
    (Ports.pair_valid hg hp hc x y q)
  intro a b hab
  have he := congrArg (fun z => z.2.val) hab
  change a.toNat = b.toNat at he
  cases a <;> cases b <;> simp_all

def isOffsetPin (pin : A → V) (offset : A → Fin (2^(p+q))) (z : V × Loc p q) : Bool := by
  classical
  exact decide (∃ a, z = (pin a,.inr (offset a)))

def offsetPinTest (pin : A → V) (offset : A → Fin (2^(p+q)))
    (enc : V × Loc p q ↪ Word d) :=
  Function.extend enc (isOffsetPin pin offset) (fun _ => false)

namespace Ports.OffsetFits

theorem mark (h : P.OffsetFits e offset) (i : Idx A F.edgeSet D) :
    isOffsetPin L.pin offset (e.index i) = pinBit i := by
  classical
  unfold isOffsetPin
  cases i with
  | inl a => exact decide_eq_true ⟨a,h.pin a⟩
  | inr j =>
    apply decide_eq_false
    rintro ⟨a,ha⟩
    exact Sum.inr_ne_inl (e.index.injective (ha.trans (h.pin a).symm))

/-- The reciprocal oracle stays unchanged, and the offset mask marks exactly
the pins on the full padded amplitude array. -/
theorem walk_eq [Fintype V] [Fintype A] [Fintype D]
    (h : P.OffsetFits e offset) (hg : F ≤ G) (ho : GraphFlow.IsOrientation F L.G)
    (T : Set V) (hv : L.Valid (fun _ => (2:ℝ)^p) (2^q)) {α : ℝ} (ha : α ≠ 0)
    (enc : V × Loc p q ↪ Word d) (x : Space A F.edgeSet D) :
    turn enc T (P.reciprocal F enc) (offsetPinTest L.pin offset enc)
      (place (clean (e.address enc)) x) =
      place (clean (e.address enc)) (Reflection.walkCLM (edgeProjector A F.edgeSet D)
        (L.vertexProjector (2^q) α T) x) := by
  apply e.turn_eq enc T hv ha
  · intro i
    exact (enc.injective.extend_apply (enc ∘ P.route F q) id (e.index i)).trans
      (congrArg enc (h.route hg ho i))
  · intro i
    exact (enc.injective.extend_apply (isOffsetPin L.pin offset) (fun _ => false)
      (e.index i)).trans (h.mark i)

end Ports.OffsetFits
end PathPrinting.Physical
