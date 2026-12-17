module

public import PathPrinting.TriadTurn

@[expose] public section
namespace PathPrinting.Blocks.Triad

/-- The two names and the whole turn board fit the bit budget. -/
theorem board_bits {k h d : ℕ} (hh : 1 ≤ h) (hr : rank k ≤ 160*h) (hd : d ≤ h) :
    Finite (Names h × Board k h d) ∧ Nat.card (Names h × Board k h d) ≤ 2^(720*h) := by
  let e : BitVec h ≃ Fin (2^h) :=
    ⟨BitVec.toFin, BitVec.ofFin, BitVec.ofFin_toFin, BitVec.toFin_ofFin⟩
  let _ : Fintype (BitVec h) := Fintype.ofEquiv _ e.symm
  have hw : Nat.card (BitVec h) = 2^h := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_fin]
  have hb : Nat.card Bool = 2^1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_bool,pow_one]
  have hz : Fintype.card (ZMod 2) = 2^1 := by rw [ZMod.card,pow_one]
  have hk (u : ℕ) : Nat.card (SeedWalk.Ladder.Bank u) = 2^(u+1) := by
    simp only [SeedWalk.Ladder.Bank,Nat.card_eq_fintype_card,Fintype.card_pi_const,
      Fintype.card_bool]
  have hc : Nat.card (Bundle k (3*h) d) =
      2^(rank k+(rank k+((3*h+1)+(d+((d+1)+1))))) := by
    rw [Nat.card_eq_fintype_card]
    simp only [Bundle,Vector,Line,Hash.Bits,B,Fintype.card_prod,Fintype.card_pi_const,
      hz,← pow_mul,one_mul,← pow_add]
  refine ⟨inferInstance, ?_⟩
  simp only [Names,Board,Panel,Front,Hear,Sample,Addr,Nat.card_prod,
    Nat.card_fin,hw,hb,hk,hc,← pow_add]
  exact Nat.pow_le_pow_right (n := 2) (by decide) (by omega)

end PathPrinting.Blocks.Triad
