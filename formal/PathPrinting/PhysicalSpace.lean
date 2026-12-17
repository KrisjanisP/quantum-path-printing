module

public import PathPrinting.LiveRead
public import PathPrinting.AccessWidth
public import PathPrinting.PhysicalCost

@[expose] public section
noncomputable section
namespace PathPrinting.Forest
open Physical
open scoped GraphFlow
variable {V X A : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a w u j r l : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X}
  {P : Ports G j} {label : V ↪ Word u}

theorem WalkReadout.Installed.rotations {L : WalkReadout V X} {D : Deck V L.Slot j}
    (h : L.Installed P label D) : D.face.rotations ≤ 4*D.rig.width := by
  rcases h with ⟨q,e,b,k,_,_,_,_,_,rfl⟩ | ⟨_,_,hi⟩
  · simp only [Head.rotations,Comparison.wires_length]
    omega
  · rw [hi]
    exact Nat.zero_le _

namespace ClockReading.Device
variable {z : ClockReading p (a+5) c T X μ w} {D : z.Device j}
  {d : z.Engine} {label : V ↪ Word (Nat.clog 2 (Fintype.card V))}
  (h : D.Valid P label)

include h in
theorem Valid.width [Fintype A] (r l : ℕ)
    (hA : Fintype.card A ≤ 2^(2*Nat.clog 2 (Fintype.card V)))
    (ht : T.getD 0 ≤ 8*Fintype.card V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    Fintype.card (Bool × A × D.Basis r l) ≤ 2^(187*Nat.clog 2 (Fintype.card V) + r*(l+1)) := by
  have hu : 20 ≤ Nat.clog 2 (Fintype.card V) := by omega
  obtain ⟨hk,hb⟩ := stage_bits hu (z.clock_bits ht ha) (z.small ht ha).2.2.1
  exact bay_width hu hb hk h.rig.width hA

include h in
theorem Valid.charge (hd : z.Priced (Nat.clog 2 (Fintype.card V)) d)
    (ht : T.getD 0 ≤ 8*Fintype.card V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hc : ∑ v, c v ≤ 2*(Fintype.card V)^2) (Q : Tariff) (l : ℕ) :
    D.deck.charge Q l (Ripple.total z.wordBits z.stages d.cost) ≤
      Q.rate (Nat.clog 2 (Fintype.card V)) l * w := by
  obtain ⟨_,hw,he,_⟩ := z.wire_bounds ht ha hc hd
  have hr := h.face.rotations.trans (Nat.mul_le_mul_left 4 h.rig.width)
  have hm := D.deck.charge_le Q l _ (by omega) h.rig.width (by omega) he
    (z.invoice_pos.trans hw.ge)
  rw [hw] at hm
  exact hm

end ClockReading.Device
end PathPrinting.Forest
