module

public import PathPrinting.StreamScale
public import PathPrinting.OfficeCard

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph CutPlan

set_option synthInstance.maxSize 512

def deskWidth (a : ℕ) :=
  107 + tapeWidth (a+3) + 3*(612+3*(10+2*(a+3+7)))

def streamWidth (a : ℕ) := deskWidth (a+2)+3+61+400+2

/-- Between ticks: the phase and active desk, remaining ticks,
residual global deadline and one optional vertex awaiting delivery. -/
abbrev Registers (V : Type) [Fintype V] (a K M : ℕ) :=
  StreamState V a × Fin (streamFuel (Fintype.card V)+1) ×
    Fin (powerCutoff (Fintype.card V) K M+1) × Option V

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} (p : G.Walk s t)

include p in
theorem desk_card (T a : ℕ) (hT : T ≤ 8*Fintype.card V)
    (ha : a+20 ≤ Nat.clog 2 (Fintype.card V)) :
    Fintype.card (Desk V T a) ≤ 2^(deskWidth a * Nat.clog 2 (Fintype.card V)) := by
  let n := Fintype.card V
  let u := Nat.clog 2 n
  let B := counterCap n T
  have hu : 20 ≤ u := by unfold u n; omega
  obtain ⟨hN,_,_,hk,_⟩ := scheme_window p T a hT ha
  have hf : 2*B+1 < 2^(50*u) := fuel_bits hu hN hT
  have hb : B < 2^(50*u) := by omega
  have hs := cell_card V (memory n (a+3)) B u (50*u) (Nat.le_pow_clog (by decide) _) hb
  have ht := tape_card p T (a+3) (by omega)
  have hp := Scribe.office_card _ _ ht hs (attempts_bits hk) hf
  refine hp.trans (Nat.pow_le_pow_right (by decide) ?_)
  change 2*u + 2 + tapeWidth (a+3)*u + 50*u +
    (2+u+3*((612+3*(10+2*(a+3+7)))*u)+50*u) ≤ deskWidth a * u
  unfold deskWidth
  linarith

include p in
theorem state_card (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    Fintype.card (StreamState V a) ≤
      2^((deskWidth (a+2)+3) * Nat.clog 2 (Fintype.card V)) := by
  let n := Fintype.card V
  let u := Nat.clog 2 n
  have hu : 20 ≤ u := by unfold u n; omega
  have hs : Fintype.card (ScaleSlot n) ≤ 2^(2*u) := by
    calc
      _ ≤ Fintype.card (Fin (8*n+1)) :=
        Fintype.card_le_of_injective ScaleSlot.toFin ScaleSlot.toFin_injective
      _ ≤ _ := by rw [Fintype.card_fin]; exact scale_bits hu
  have hp := Scribe.phase_card (fun i : ScaleSlot n => Desk V i.val (a+2)) hs
    (fun i => desk_card p i.val (a+2) (Nat.le_of_lt_succ i.isLt) (by omega))
  apply hp.trans
  apply Nat.pow_le_pow_right (by decide)
  change 1 + 2*u + deskWidth (a+2)*u ≤ (deskWidth (a+2)+3)*u
  rw [Nat.add_mul]
  omega

include p in
theorem registers_card (a K M : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hk : K ≤ Fintype.card V) (hm : M ≤ 2*(Fintype.card V)^2) :
    Fintype.card (Registers V a K M) ≤
      2^(streamWidth a * Nat.clog 2 (Fintype.card V)) := by
  let n := Fintype.card V
  let u := Nat.clog 2 n
  have hu : 20 ≤ u := by unfold u n; omega
  have hf := streamFuel_bits hu
  have hc := powerCutoff_bits hu hk hm
  have hv : Fintype.card (Option V) ≤ 2^(2*u) := by
    rw [Fintype.card_option]
    have hn : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨s⟩
    exact le_trans (show n+1 ≤ 8*n by omega) (scale_bits hu).le
  simp only [Registers,Fintype.card_prod,Fintype.card_fin]
  apply (Nat.mul_le_mul (state_card p a ha) (Nat.mul_le_mul
    (Nat.succ_le_of_lt hf) (Nat.mul_le_mul (Nat.succ_le_of_lt hc) hv))).trans
  simp only [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold streamWidth u n
  ring_nf
  exact le_rfl

include p in
/-- A fixed-width encoding exists even for unreachable states
and failed checks. This counts persistent state, not scratch inside a tick. -/
theorem registers_bits (a K M : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hk : K ≤ Fintype.card V) (hm : M ≤ 2*(Fintype.card V)^2) :
    Nonempty (Registers V a K M ↪ (Fin (streamWidth a * Nat.clog 2 (Fintype.card V)) → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  exact registers_card p a K M ha hk hm

end PathPrinting.Forest
