module

public import PathPrinting.ShotCard
public import PathPrinting.FrameWidth

@[expose] public section
namespace PathPrinting.Electrical.Board
open Spool

set_option synthInstance.maxSize 1024

/-- In addition to all switch rows, retain the two public cuts, the
running count of passing tests, the current survey and one band sample. -/
abbrev TestBank (m L r : ℕ) :=
  Shelf m L × Cut m × Cut r × Fin (r+1) × Datum m L × Triple m

private theorem count_room (N j : ℕ) (hj : j ≠ 0) :
    Fintype.card (Fin (N^j+1)) ≤ 2^(j*N) := by
  rw [Fintype.card_fin,Nat.mul_comm j N,pow_mul]
  exact Nat.pow_lt_pow_left Nat.lt_two_pow_self hj

private theorem cut_room (N j : ℕ) (hj : j ≠ 0) :
    Fintype.card (Cut (N^j)) ≤ 2^(j*N+1) := by
  simpa only [Cut,Fintype.card_option,Fintype.card_fin] using card_option (count_room N j hj)

variable {N : ℕ}

theorem sample_room (hn : 1 ≤ N) : Fintype.card (Sample (N^200)) ≤ 2^(201*N) :=
  (card_option (count_room N 200 (by decide))).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem triple_room (hn : 1 ≤ N) : Fintype.card (Triple (N^200)) ≤ 2^(603*N) := by
  have h := sample_room hn
  exact (card_prod h (card_prod h h)).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem datum_room (hn : 1 ≤ N) : Fintype.card (Datum (N^200) (5*N)) ≤ 2^(809*N) := by
  have he : Fintype.card (Fin (5*N+1)) ≤ 2^(5*N) := by
    rw [Fintype.card_fin]
    exact Nat.lt_two_pow_self
  apply (card_prod he (card_prod (sample_room hn) (triple_room hn))).trans
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem switches_room (hn : 1 ≤ N) :
    Fintype.card (Switches (N^200) (5*N)) ≤ 2^(8087*N) := by
  have hb : Fintype.card Bool ≤ 2^1 := by decide
  have ha := card_option (datum_room hn)
  have hp := card_option (card_prod hb (card_prod (datum_room hn) (triple_room hn)))
  have hw : Fintype.card (Windows (N^200) (5*N)) ≤ 2^(5656*N) := by
    unfold Windows
    rw [Fintype.card_fun,Fintype.card_bool]
    apply (Nat.pow_le_pow_left (card_prod hp hp) 2).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (card_prod ha (card_prod ha (card_prod hb (card_prod ha hw)))).trans
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem shelf_room (hn : 1 ≤ N) :
    Fintype.card (Shelf (N^200) (5*N)) ≤ 2^(64696*N^2) := by
  unfold Shelf
  rw [Fintype.card_fun,Fintype.card_fin]
  apply (Nat.pow_le_pow_left (switches_room hn) _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_left (8087*N) (show 5*N+3 ≤ 8*N by omega)).trans (le_of_eq (by ring))

theorem testBank_room (hn : 1 ≤ N) :
    Fintype.card (TestBank (N^200) (5*N) (N^6)) ≤ 2^(66322*N^2) := by
  apply (card_prod (shelf_room hn) (card_prod (cut_room N 200 (by decide))
    (card_prod (cut_room N 6 (by decide)) (card_prod (count_room N 6 (by decide))
      (card_prod (datum_room hn) (triple_room hn)))))).trans
  apply Nat.pow_le_pow_right (by decide)
  have h : N ≤ N^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hn
  omega

end PathPrinting.Electrical.Board
