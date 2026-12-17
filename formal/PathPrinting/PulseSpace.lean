module

public import PathPrinting.PulseExpansion
public import PathPrinting.CompactRecipe

@[expose] public section
noncomputable section
namespace PathPrinting

open scoped Classical

theorem Recipe.Stores.compact {P : Pricing} {A : Type} {t : Recipe P A} {N : ℕ}
    (h : t.Stores N) : t.compact.Stores N := by
  obtain ⟨W,hw,hc⟩ := h
  refine ⟨W.image Recipe.compact,Finset.card_image_le.trans hw,?_⟩
  induction t with
  | stop a => exact Finset.mem_image_of_mem Recipe.compact hc
  | reserve w t ih =>
    cases w with
    | zero => exact ih hc.2
    | succ w => exact ⟨Finset.mem_image_of_mem Recipe.compact hc.1,ih hc.2⟩
  | ask p w ok next ih =>
    exact ⟨Finset.mem_image_of_mem Recipe.compact hc.1,fun x hx => ih x (hc.2 x hx)⟩

namespace Forest
variable {V A : Type} [Fintype V] {m u d : ℕ}

theorem packet_bits (hu : 1 ≤ u) (hv : Fintype.card V ≤ 2^u) (hm : m < 2^(400*u)) :
    packetSize V m ≤ 2^(802*u) := by
  let z := 2^u
  have hz : 2 ≤ z := by simpa [z] using Nat.pow_le_pow_right (show 0 < 2 by decide) hu
  have h : Room z (m+1) 400 := by
    refine ⟨hz,?_⟩
    unfold z
    rw [← pow_mul,Nat.mul_comm]
    exact hm
  have v : Room z (Fintype.card V) 1 := ⟨hz,by simpa [z]⟩
  have c : Room z 2 1 := ⟨hz,by simpa⟩
  exact (((h.pow 2).add (v.pow 2)).add c).bits

/-- The bound is additive in register widths: just one active packet
at a time. This also covers zero-length packets and a zero deadline. -/
theorem Lowering.pulse_space {P S : Pricing} (l : Lowering V P S) {t : Recipe P A} (hw : t.Within m)
    (ht : t.Stores (2^d)) (hu : 1 ≤ u) (hv : Fintype.card V ≤ 2^u)
    (hm : m < 2^(400*u)) :
    let b := (l.pulsed t).compact
    b.law = t.law ∧ b.Within m ∧ b.NoZeroReserve ∧ b.Stores (2^(d+802*u)) := by
  intro b
  refine ⟨(Recipe.compact_law _).trans (l.pulsed_law t),
    Recipe.compact_within _ _ (l.pulsed_within hw), Recipe.compact_noZeroReserve _,?_⟩
  rw [pow_add]
  exact (l.pulsed_stores hw ht).compact.mono (Nat.mul_le_mul_left _ (packet_bits hu hv hm))

theorem pulse_space {t : Recipe (WalkDraw V) A} (hw : t.Within m)
    (ht : t.Stores (2^d)) (hu : 1 ≤ u) (hv : Fintype.card V ≤ 2^u)
    (hm : m < 2^(400*u)) :
    let b := (pulsed t).compact
    b.law = t.law ∧ b.Within m ∧ b.NoZeroReserve ∧ b.Stores (2^(d+802*u)) :=
  walkLowering.pulse_space hw ht hu hv hm

end Forest
end PathPrinting
