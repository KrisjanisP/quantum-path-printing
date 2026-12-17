module

public import PathPrinting.Graft
public import PathPrinting.PulsePacket

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open scoped Classical
variable {V A X : Type} [Fintype V] {p : PMF X} {w m N : ℕ}

def WalkDraw.unitBlock (ok : WalkDraw V X p w) := ok.packet.choose

theorem WalkDraw.unit_spec (ok : WalkDraw V X p w) :
    ok.unitBlock.law = ticket p w ∧ ok.unitBlock.Within w ∧
      ok.unitBlock.Stores (packetSize V w) :=
  ok.packet.choose_spec

structure Lowering (V : Type) [Fintype V] (P S : Pricing) : Prop where
  packet : ∀ X p w, P X p w → Packet V S X p w

theorem walkLowering : Lowering V (WalkDraw V) (Pulse V) := ⟨fun _ _ _ ok => ok.packet⟩

namespace Lowering
variable {P S : Pricing}

/-- Use one expansion for a given named request, including in the
continuations of all paths that merge at the same residual recipe. -/
def pulsed (l : Lowering V P S) : Recipe P A → Recipe S A
  | .stop a => .stop a
  | .reserve w t => .reserve w (l.pulsed t)
  | .ask _ _ ok next => (l.packet _ _ _ ok).choose.follow (fun x => l.pulsed (next x))

theorem pulsed_law (l : Lowering V P S) (t : Recipe P A) : (l.pulsed t).law = t.law := by
  induction t with
  | stop => rfl
  | reserve w t ih => simp only [pulsed,Recipe.law,ih]
  | ask p w ok next ih =>
    simp only [pulsed,Recipe.law_follow,(l.packet _ _ _ ok).choose_spec.1,Recipe.law,ih]

theorem pulsed_within (l : Lowering V P S) {t : Recipe P A} (h : t.Within m) :
    (l.pulsed t).Within m := by
  induction t generalizing m with
  | stop => trivial
  | reserve w t ih => exact ⟨h.1,ih h.2⟩
  | ask p w ok next ih =>
    rw [pulsed]
    exact (l.packet _ _ _ ok).choose_spec.2.1.follow h.1 (fun x => ih x (h.2 x))

private def unitPool (l : Lowering V P S) (ok : P X p w) := (l.packet _ _ _ ok).choose_spec.2.2.choose

private def fragment (l : Lowering V P S) : Recipe P A → Finset (Recipe S A)
  | .stop a => {.stop a}
  | .reserve w t => {.reserve w (l.pulsed t)}
  | .ask _ _ ok next =>
    (unitPool l ok).image (fun t => t.follow (fun x => l.pulsed (next x)))

private theorem fragment_card (l : Lowering V P S) {t : Recipe P A} (hm : t.Within m) :
    (fragment l t).card ≤ packetSize V m := by
  cases t with
  | stop => simp only [fragment,Finset.card_singleton,packetSize]; omega
  | reserve => simp only [fragment,Finset.card_singleton,packetSize]; omega
  | ask p w ok next =>
    have hw : w ≤ m := hm.1
    rw [fragment]
    apply Finset.card_image_le.trans
    apply (l.packet _ _ _ ok).choose_spec.2.2.choose_spec.1.trans
    unfold packetSize
    gcongr

private theorem fragment_covers (l : Lowering V P S) {t : Recipe P A}
    {W : Finset (Recipe P A)} (hc : t.Covered W) :
    (l.pulsed t).Covered (W.biUnion (fragment l)) := by
  induction t with
  | stop a => exact Finset.mem_biUnion.mpr ⟨_,hc,Finset.mem_singleton_self _⟩
  | reserve w t ih =>
    exact ⟨Finset.mem_biUnion.mpr ⟨_,hc.1,Finset.mem_singleton_self _⟩,ih hc.2⟩
  | ask p w ok next ih =>
    rw [pulsed]
    apply (l.packet _ _ _ ok).choose_spec.2.2.choose_spec.2.follow
    · intro s hs
      exact Finset.mem_biUnion.mpr ⟨_,hc.1,Finset.mem_image_of_mem _ hs⟩
    · intro x j hx
      rw [(l.packet _ _ _ ok).choose_spec.1,ticket] at hx
      obtain ⟨y,hy,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      have : y = x := (Prod.mk.inj he).1
      subst x
      exact ih y (hc.2 y hy)

/-- Switching from whole rows to individual measurements multiplies
the number of residual recipes by a single packet bound, independently
of how many rows a branch visits. -/
theorem pulsed_stores (l : Lowering V P S) {t : Recipe P A} (hm : t.Within m)
    (h : t.Stores N) : (l.pulsed t).Stores (N * packetSize V m) := by
  obtain ⟨W,hw,hc⟩ := h
  let U := W.filter (fun r => r.Within m)
  refine ⟨U.biUnion (fragment l),?_,fragment_covers l (hc.subset_within hm)⟩
  calc
    _ ≤ ∑ t ∈ U, (fragment l t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ U, packetSize V m := Finset.sum_le_sum
      (fun _ ht => fragment_card l (Finset.mem_filter.mp ht).2)
    _ = U.card * packetSize V m := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans hw)

end Lowering

def pulsed (t : Recipe (WalkDraw V) A) : Recipe (Pulse V) A := walkLowering.pulsed t

theorem pulsed_law (t : Recipe (WalkDraw V) A) : (pulsed t).law = t.law :=
  walkLowering.pulsed_law t

theorem pulsed_within {t : Recipe (WalkDraw V) A} (h : t.Within m) :
    (pulsed t).Within m := walkLowering.pulsed_within h

theorem pulsed_stores {t : Recipe (WalkDraw V) A} (hm : t.Within m)
    (h : t.Stores N) : (pulsed t).Stores (N * packetSize V m) :=
  walkLowering.pulsed_stores hm h

end PathPrinting.Forest
