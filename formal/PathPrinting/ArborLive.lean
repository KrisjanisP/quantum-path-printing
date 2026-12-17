module

public import PathPrinting.ArborPanel

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor.Front
open Physical
open scoped GraphFlow

theorem live {n D q : ℕ} {X : Type} {G : SimpleGraph (Fin n)}
    (P : Ports G (Nat.clog 2 D)) (hd : 0 < D) (hD : D ≤ population n)
    (hp : ∀ v, ports G v ≤ D) (hu : 20 ≤ digits n) (L : WalkReadout (Fin n) X)
    (hg : L.G ≤ G) (hc : L.c = seats n D) (ha : L.α ≠ 0) (hh : L.h = 2^q)
    (hq : q ≤ 21*digits n) (hi : Function.Injective L.pin)
    (keep : Fin n → Fin n → Bool) (test : Fin n → Bool) (hk : Adapter.Keeps G L.G keep)
    (ht : L.target = {x | test x = true}) (pins : Fin 2 → Option (Fin n))
    (ho : ∀ v, (∃ i : Fin 2, pins i = some v) ↔ ∃ i : L.A, L.pin i = v)
    (boot : PinProgram (digits n+1+(Nat.clog 2 D+q)))
    (hl : boot.run = Ripple.inject (parked (pinWords (names n) (Nat.clog 2 D) q L.pin hi))
      (fun i => L.α * L.s i)) :
    let R := attached (p := Nat.clog 2 D) q pins boot
    R.Fitted L G P (R.panel.face (naming n) keep test) := by
  have hr : Nat.clog 2 D ≤ digits n := Nat.clog_mono_right 2 hD
  have hw : digits n+1+(Nat.clog 2 D+q) ≤ 27*digits n := by omega
  have hcap : D ≤ slotCapacity D := (slotCapacity_bounds hd).1
  have hv' : L.layout.Valid (fun v => (L.c v : ℝ)) (L.h : ℝ) :=
    Layout.layout_valid _ _ _ _
      (fun v => (inc_le_ports hg _ (Search.net_ok L.G) v).trans
        (by rw [hc]; exact (hp v).trans hcap))
      (Layout.pinCount_le_of_injective _ _ _ hi
        (fun v => by rw [hc]; exact hd.trans_le hcap)
        (by rw [hh]; exact one_le_pow₀ (by decide)))
  have hv : L.layout.Valid (fun _ => (2:ℝ)^Nat.clog 2 D) (2^q) := by
    simpa only [hc,seats,slotCapacity,hh,Nat.cast_pow,Nat.cast_ofNat] using hv'
  obtain ⟨e,he⟩ := P.wiring hg (Search.net_ok L.G) hi hv
  let enc := bus (names n) (Nat.clog 2 D) q
  let U := P.walk L.G L.target L.pin enc
  refine ⟨e.address enc,U,?_,?_⟩
  · refine ⟨Or.inl ⟨q,e,boot,hh,hg,he,hv,rfl⟩,hw,?_,
      e.turn_norm L.target hv enc _ _,Or.inl ?_⟩
    · change boot.run = Ripple.inject (parked (e.address enc))
        (fun i => Slots.start L.G.edgeSet L.Spares L.α L.s i)
      rw [start_inject,wired_pins e (names n) hi he.pin]
      exact hl
    · intro x
      have heq := he.walk_eq hg (Search.net_ok L.G) L.target hv ha enc x
      have hh' : (L.h : ℝ) = 2^q := by exact_mod_cast hh
      rw [← hh'] at heq
      exact heq
  · refine Or.inl ⟨q,e,boot,keep,hh,hg,he,hv,hk,?_⟩
    simp only [attached,Panel.face,U,enc]
    rw [ht,busPin_owners (naming n) (Nat.clog 2 D) q L.pin pins ho]

end PathPrinting.Forest.Arbor.Front
