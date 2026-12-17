module

public import PathPrinting.ShotPanel

@[expose] public section
namespace PathPrinting.Electrical.Board.Slide
open Spool

/-- Two buffers (allowing a copy on update), eight optional indices,
four tallies and eight flags. The score row lives in the ranking table. -/
abbrev File (b : ℕ) :=
  (Fin b → Option (Fin (b+1))) × (Fin b → Option (Fin (b+1))) ×
    (Fin 8 → Option (Fin (b+1))) × (Fin 4 → Fin (b*b+1)) × (Fin 8 → Bool)

theorem file_room {b a : ℕ} (h : b+1 ≤ 2^a) :
    Fintype.card (File b) ≤ 2^(2*b*(a+1)+16*a+16) := by
  have vec {X : Type} [Fintype X] {d u : ℕ} (hx : Fintype.card X ≤ 2^u) :
      Fintype.card (Fin d → X) ≤ 2^(d*u) := by
    rw [Fintype.card_fun,Fintype.card_fin,Nat.mul_comm d,pow_mul]
    exact Nat.pow_le_pow_left hx d
  have hc : Fintype.card (Fin (b*b+1)) ≤ 2^(2*a) := by
    rw [Fintype.card_fin,two_mul,pow_add]
    exact (show b*b+1 ≤ (b+1)*(b+1) by nlinarith).trans (Nat.mul_le_mul h h)
  have hf : Fintype.card (Fin (b+1)) ≤ 2^a := by rwa [Fintype.card_fin]
  have ho := card_option hf
  have hb : Fintype.card Bool ≤ 2^1 := by decide
  apply (card_prod (vec ho) (card_prod (vec ho)
    (card_prod (vec ho) (card_prod (vec hc) (vec hb))))).trans
  exact le_of_eq (by congr 1; ring)

theorem file_bits {b N : ℕ} (h : b ≤ N^6) (hn : 1 ≤ N) :
    Fintype.card (File b) ≤ 2^((14*b+112)*N) := by
  have hp : N^6+1 ≤ 2^(6*N) := by
    rw [Nat.mul_comm 6 N,pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
  apply (file_room ((Nat.succ_le_succ h).trans hp)).trans
  apply Nat.pow_le_pow_right (by decide)
  have hb := Nat.mul_le_mul_left (2*b) (show 6*N+1 ≤ 7*N by omega)
  have hs : 96*N+16 ≤ 112*N := by omega
  nlinarith only [hb,hs]

theorem file_joint {B N : ℕ} (h : B*N ≤ N^6) (hn : 1 ≤ N) :
    Fintype.card (File (B*N)) ≤ 2^((14*B+112)*N^2) := by
  apply (file_bits h hn).trans
  apply Nat.pow_le_pow_right (by decide)
  have hs : N ≤ N^2 := by rw [sq]; simpa using Nat.mul_le_mul_left N hn
  calc
    (14*(B*N)+112)*N = 14*B*N^2+112*N := by ring
    _ ≤ 14*B*N^2+112*N^2 := Nat.add_le_add_left (Nat.mul_le_mul_left 112 hs) _
    _ = (14*B+112)*N^2 := by ring

end PathPrinting.Electrical.Board.Slide
