module

public import PathPrinting.RaceFlat

@[expose] public section
namespace PathPrinting.Electrical.Race
open Ten Spool

variable {V I : Type} [Fintype V] [Fintype I] {n d : ℕ}

instance stripFintype : Fintype (Strip V I n d) :=
  @Pi.instFintype (Fin d) (fun _ => Option (Mark V I n d)) _ _
    (fun _ => inferInstanceAs (Fintype (Option (Mark V I n d))))

theorem header_card (hv : Fintype.card V ≤ 2^size n) (hi : Fintype.card I ≤ 2^size n)
    (hn : n+1 ≤ 2^size n) :
    Fintype.card (Header V I n d) ≤ 2^(1630*size n+2*d+12) := by
  have hf : Fintype.card (Fin (Script.fuel d+2)) ≤ 2^(2+d) := by
    rw [Fintype.card_fin,Script.fuel_eq,pow_add]
    exact Nat.mul_le_mul_right _ (by decide)
  have hd : Fintype.card (Fin (d+1)) ≤ 2^d := by
    rw [Fintype.card_fin]
    exact Nat.lt_two_pow_self
  apply (card_prod (card_option (card_prod hv hv))
    (card_prod hf (card_prod hd (card_prod (Verifier.card_bank n (size n) hv hn)
      (card_prod (panel_card n) (duel_card hv hi hn)))))).trans
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Every position can hold either a header or one writer frame. There
are d positions altogether, not d positions per level. -/
theorem strip_card (hv : Fintype.card V ≤ 2^size n) (hi : Fintype.card I ≤ 2^size n)
    (hn : n+1 ≤ 2^size n) :
    Fintype.card (Strip V I n d) ≤ 2^(d*(1630*size n+2*d+14)) := by
  have ht := header_card (d := d) hv hi hn
  have hf : Fintype.card (FrameCode V I) ≤ 2^(1630*size n+2*d+12) := by
    apply (card_prod hv (card_prod hi (card_prod hv (card_prod hv
      (by decide : Fintype.card Bool ≤ 2^1))))).trans
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hm : Fintype.card (Mark V I n d) ≤ 2^(1630*size n+2*d+13) := by
    rw [Fintype.card_sum,pow_succ 2 (1630*size n+2*d+12)]
    omega
  rw [@Fintype.card_fun (Fin d) (Option (Mark V I n d)) _ _ _,Fintype.card_fin,
    Nat.mul_comm d,pow_mul]
  exact Nat.pow_le_pow_left (card_option hm) d

end PathPrinting.Electrical.Race
