module

public import PathPrinting.Actuation
public import PathPrinting.ReadingBasis
public import PathPrinting.StopModels

@[expose] public section
noncomputable section
namespace PathPrinting.Forest
open Physical Slots
open scoped GraphFlow

variable {V X : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a w D : ℕ} {T : Option ℕ} {μ : PMF X}

/-- One supplied port oracle and vertex labelling work across the whole
menu. Invalid answers cannot cause a request for a non-dyadic layout. -/
theorem ClockReading.assemble
    (z : ClockReading p (a+5) (fun _ => slotCapacity D) T X μ w)
    (P : Ports G (Nat.clog 2 D)) (label : V ↪ Word (Nat.clog 2 (Fintype.card V)))
    (hne : s ≠ t) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (ht : T.getD 0 ≤ 8*Fintype.card V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    ∃ R : Rig z.readout.Slot, z.readout.Correct P label R := by
  let u := Nat.clog 2 (Fintype.card V)
  let r := Nat.clog 2 D
  let L := z.readout
  have hu : 20 ≤ u := by unfold u; omega
  obtain ⟨hg,hc,hα,q,hq⟩ := z.shape
  obtain ⟨_,hA,_,hh⟩ := z.small ht ha
  have hq' : q ≤ 21*u := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hq ▸ hh)
  have hw : u+1+(r+q) ≤ 27*u := by
    have hr : r ≤ u := Nat.clog_mono_right 2 hD
    omega
  rcases z.pins hne with hi | hf
  · have hpos := hd.trans_le (slotCapacity_bounds hd).1
    have hv : L.layout.Valid (fun _ => (2:ℝ)^r) (2^q) := by
      have he := z.valid_of_pin hi (fun _ => hpos)
        (fun v => (hp v).trans (slotCapacity_bounds hd).1)
      have hh' : (z.readout.h:ℝ) = 2^q := by exact_mod_cast hq
      rw [hh'] at he
      simp only [slotCapacity,Nat.cast_pow,Nat.cast_ofNat] at he
      exact he
    obtain ⟨e,he⟩ := P.wiring hg (Search.net_ok L.G) hi hv
    let enc := bus label r q
    obtain ⟨b,_,hb⟩ := z.prepared (e.address enc)
    refine ⟨⟨_,e.address enc,b,P.walk L.G L.target L.pin enc⟩,
      Or.inl ⟨q,e,b,hq,hg,he,hv,rfl⟩,hw,hb,e.turn_norm L.target hv enc _ _,Or.inl ?_⟩
    intro x
    have hw' := he.walk_eq hg (Search.net_ok L.G) L.target hv hα enc x
    have hh' : (L.h:ℝ) = 2^q := by exact_mod_cast hq
    rw [← hh'] at hw'
    exact hw'
  · have hcs : ∑ v, L.c v ≤ 2*(Fintype.card V)^2 := by
      change ∑ v, z.readout.c v ≤ _
      rw [hc,sq,← mul_assoc]
      apply (slot_total V (hd.trans_le hD) hd).2.trans
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD)
    have hcard : Fintype.card L.Slot ≤ Fintype.card (Word (27*u)) := by
      rw [Fintype.card_pi_const,Fintype.card_bool]
      exact slot_basis_bits L.G L.pin L.c hA hu (Nat.le_pow_clog (by decide) _) hcs hh
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    obtain ⟨b,_,hb⟩ := z.prepared e
    exact ⟨⟨_,e,b,1⟩,Or.inr ⟨hf,rfl⟩,le_rfl,hb,fun _ => rfl,Or.inr ⟨hf,rfl⟩⟩

end PathPrinting.Forest
