module

public import PathPrinting.FrameDepth
public import PathPrinting.FrameWidth
public import PathPrinting.FrameTimer

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Ten

namespace Spool

/-- Include the startup state and the full ranges of the two residual
counters. Fuel starts at `Script.fuel d + 1`, including the source tick. -/
abbrev Boundary (V I : Type) (d m : ℕ) :=
  Option (State V I d) × Fin (Script.fuel d+2) × Fin (m+1)

abbrev Banks (V I : Type) (d m : ℕ) :=
  Store V I d × Fin (Script.fuel d+2) × Fin (m+1)

def save {V I : Type} {d m : ℕ} : Boundary V I d m ↪ Banks V I d m where
  toFun z := (pack z.1,z.2)
  inj' := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    have he := pack_injective (congrArg Prod.fst h : pack a = pack b)
    have hij : i = j := congrArg Prod.snd h
    exact Prod.ext he hij

theorem banks_card {V I : Type} [Fintype V] [Fintype I] {u d m w : ℕ}
    (hu : 0 < u) (hv : Fintype.card V ≤ 2^u) (hi : Fintype.card I ≤ 2^u) (hm : m < 2^w) :
    Fintype.card (Banks V I d m) ≤ 2^((4*u+d*(6*u))+((2+d)+w)) := by
  have hf : Script.fuel d+2 ≤ 2^(2+d) := by
    rw [Script.fuel_eq,pow_add]
    exact Nat.mul_le_mul_right _ (by decide)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    pow_add _ (4*u+d*(6*u)),pow_add _ (2+d)]
  exact Nat.mul_le_mul (store_card hu hv hi) (Nat.mul_le_mul hf hm)

end Spool

def outerBits (R : Rules) (n : ℕ) :=
  (836+frameFactor R)*size n + 6*frameFactor R*(size n)^2

def timer (R : Rules) (g n K : ℕ) (M : ℝ) :=
  exchange n * (driver R g n).deadline (1/256) n K M

theorem Ten.Public.banks {R : Rules} {g n K : ℕ} {β α M : ℝ}
    (h : Public R g n β α) {V I : Type} [Fintype V] [Fintype I]
    (hn : Fintype.card V = n) (hi : Fintype.card I ≤ 2^size n)
    (hk : K ≤ n) (hm : M ≤ 2*(n:ℝ)^2) :
    Fintype.card (Spool.Banks V I (2*(driver R g n).depth) (timer R g n K M)) ≤
      2^outerBits R n := by
  have hs : 1 ≤ size n := by have := (size_spec h.order).1; omega
  have hv : Fintype.card V ≤ 2^size n := by
    rw [hn]
    exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) ((Nat.clog_mono_right 2 (show n ≤ 2*n by omega)).trans
        (logs h.order).2.1))
  apply (Spool.banks_card (d := 2*(driver R g n).depth) hs hv hi (h.timer_bound hk hm)).trans
  apply Nat.pow_le_pow_right (by decide)
  unfold outerBits
  have hd := h.frame_depth
  nlinarith [Nat.mul_le_mul_right (6*size n) hd]

end PathPrinting.Electrical
