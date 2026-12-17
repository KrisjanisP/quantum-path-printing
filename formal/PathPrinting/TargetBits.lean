module

public import PathPrinting.TargetData

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

theorem targetData_card (V : Type) [Fintype V]
    (hu : 1 ≤ Nat.clog 2 (Fintype.card V)) :
    let u := Nat.clog 2 (Fintype.card V)
    Fintype.card (TargetData V (Direction.width (Fintype.card V))) ≤ 2^(80*u) := by
  classical
  let u := Nat.clog 2 (Fintype.card V)
  let r := Direction.width (Fintype.card V)
  have hr : r = 10*u := rfl
  have hp : 1 ≤ 2^r := Nat.one_le_pow _ _ (by decide)
  have hpu : 1 ≤ 2^u := Nat.one_le_pow _ _ (by decide)
  have hn : Fintype.card V ≤ 2^u := Nat.le_pow_clog (by decide) _
  have hs : Fintype.card (Hash.Seed r) ≤ 2^(3*r) := by
    simp only [Hash.Seed, Hash.Bits, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, ZMod.card, ← pow_add]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hj : r+1 ≤ 2^r := by
    induction r with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have : 1 ≤ 2^n := Nat.one_le_pow _ _ (by decide)
      omega
  have hcard : Fintype.card (TargetData V r) =
      (Fintype.card V+1) *
        (Fintype.card (Hash.Seed r) * (r+1) * (2^r+1) *
          (2^r * (2^r+1)+1)+1) := by
    simp [TargetData, Fintype.card_prod, Fintype.card_option, mul_assoc]
  rw [hcard]
  have hb : (Fintype.card V+1) *
      (Fintype.card (Hash.Seed r) * (r+1) * (2^r+1) *
        (2^r * (2^r+1)+1)+1) ≤
      (2^u*2) * (2^(3*r) * 2^r * (2^r*2) * (2^r*2^r*4)*2) := by
    have hinner : 2^r * (2^r+1)+1 ≤ 2^r*2^r*4 := by nlinarith
    have hmain : Fintype.card (Hash.Seed r) * (r+1) * (2^r+1) *
        (2^r * (2^r+1)+1) ≤ 2^(3*r) * 2^r * (2^r*2) * (2^r*2^r*4) := by
      gcongr
      nlinarith
    have hpos : 1 ≤ 2^(3*r) * 2^r * (2^r*2) * (2^r*2^r*4) := by
      apply Nat.succ_le_iff.mpr
      positivity
    apply Nat.mul_le_mul
    · omega
    · omega
  calc
    _ ≤ _ := hb
    _ = 2^(u+7*r+5) := by
      rw [show u+7*r+5 = u+3*r+r+r+(r+r)+5 by omega]
      simp only [pow_add, pow_succ]
      ring
    _ ≤ 2^(80*u) := by
      apply Nat.pow_le_pow_right (by decide)
      omega

end PathPrinting.Forest
