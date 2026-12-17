module

public import PathPrinting.ArborScreen

@[expose] public section
namespace PathPrinting.Forest.Screen

open Blocks.Triad SeedWalk

theorem guard_length {n a T : ℕ} (ha : a+22 ≤ Nat.clog 2 n)
    (hu : 0 < Nat.clog 2 n) (f : CutFields n (a+5) T) :
    (guard hu f).gates.length ≤ 120*(a+22)*(Nat.clog 2 n)^3 := by
  rcases f with _ | ⟨w,levels,s⟩
  · exact Nat.zero_le _
  let u := Nat.clog 2 n
  let L := listSize n (a+5)
  let c := Hash.probeCost (hashBits n)
  let p : Fin L → List (Row (hashBits n)) := fun i =>
    visitRow (n := n) (seeds (tapeLayouts n hu).1 w i)
      (startLog n (a+5) T - baseLog n * (levels i).val)
  change (lineup (n := n) (a := a) p s).length ≤ 120*(a+22)*u^3
  have hp (i : Fin L) : (p i).length = c := row_length _ _ _ _
  simp only [lineup,List.length_append,List.length_map,turn_length,array_length p c hp]
  change 2*u+1 + (L*c+(2*L+1)) + (skip s).length ≤ 120*(a+22)*u^3
  have hRows : L*c+(2*L+1) ≤ cutProbeCost n a := by
    rw [cutProbeCost,Ripple.program_length]
    change L*c+(2*L+1) ≤ 2*L*c+(2*L+1)
    rw [two_mul,Nat.add_mul]
    omega
  have hu3 : u ≤ u^3 := by
    have h : 1 ≤ u^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt hu))
    calc
      u = 1*u := (Nat.one_mul u).symm
      _ ≤ u^2*u := Nat.mul_le_mul_right u h
      _ = u^3 := (pow_succ u 2).symm
  have hExtra : (2*u+1) + (skip s).length ≤ 10*(a+22)*u^3 := by
    have hs : (skip s).length ≤ 2*(2*(2*u+1)+1) := skip_length s
    calc
      _ ≤ 20*u := by omega
      _ ≤ _ := Nat.mul_le_mul (by omega) hu3
  calc
    _ = (L*c+(2*L+1)) + ((2*u+1) + (skip s).length) := by ac_rfl
    _ ≤ 110*(a+22)*u^3 + 10*(a+22)*u^3 :=
      Nat.add_le_add (hRows.trans (cutProbeCost_le n a ha)) hExtra
    _ = _ := by ring

theorem card_store {n a : ℕ} (ha : a+22 ≤ Nat.clog 2 n) :
    Fintype.card (Store n a) ≤ 2^((2*a+60)*Nat.clog 2 n) := by
  let u := Nat.clog 2 n
  let L := listSize n (a+5)
  have hHear : Fintype.card (Hear u) = 2^(u+2) := by
    simp only [Hear,Ladder.Bank,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_bool,← pow_succ]
  change Fintype.card (Hear u × ArrayStore (RowStore (hashBits n)) L × SkipStore (2*u)) ≤
    2^((2*a+60)*u)
  rw [Fintype.card_prod,hHear,Fintype.card_prod,card_array,card_row,card_skip,
    ← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change (u+2) + ((2*(4*u)+2 + (2*L+2)) + 2*(2*u+3)) ≤ (2*a+60)*u
  have hL : L ≤ (a+22)*u := listSize_linear n (a+2) ha
  have hu : 22 ≤ u := by unfold u; omega
  nlinarith only [Nat.mul_le_mul_left 2 hL,hu]

end PathPrinting.Forest.Screen
