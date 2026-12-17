module

public import PathPrinting.PortalCodec
public import PathPrinting.PortalChain

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open SimpleGraph Finset Inspection

/-- Bound the joint state count of the portal table and its agenda. -/
theorem memory {c : Sheet} {n : ℕ} (a b : Fin n) (es : List (Sym2 (Fin n)))
    (h : c.Fits n) (he : es.length ≤ c.w) (hh : c.H ≤ 2^c.h) :
    Nat.card {t : Table (Fin n) (c.Seed n) //
      (∀ v ∉ points a b es, t v = blank a c.H) ∧ (∀ v, (t v).score ≤ c.H+1)} *
      Nat.card {s : Finset (Fin n) // s ⊆ points a b es} ≤
      2^(width c.w*(348*c.h^2+2*c.h+4)) := by
  have hwide := h.wide
  have htwo : 2 ≤ 2^c.h := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ c.h by omega))
  have hH : c.H+2 ≤ 2^(c.h+1) := by
    rw [pow_succ, Nat.mul_two]
    exact Nat.add_le_add hh htwo
  have hs : Fintype.card (c.Seed n)+1 ≤ 2^(348*c.h^2+1) := by
    rw [pow_succ, Nat.mul_two]
    exact Nat.add_le_add h.seed (Nat.one_le_pow _ _ (by decide))
  have hp : (points a b es).card ≤ width c.w :=
    (points_card a b es).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 he) _)
  have htag : (c.H+2)*n*(Fintype.card (c.Seed n)+1)*2 ≤ 2^(348*c.h^2+2*c.h+4) := calc
    _ ≤ 2^(c.h+1)*2^c.h*2^(348*c.h^2+1)*2^1 :=
      Nat.mul_le_mul_right 2 (Nat.mul_le_mul (Nat.mul_le_mul hH h.pins) hs)
    _ ≤ _ := by
      rw [← pow_add, ← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      omega
  calc
    _ ≤ ((c.H+2)*n*(Fintype.card (c.Seed n)+1))^(points a b es).card *
        2^(points a b es).card :=
      Nat.mul_le_mul
        (by simpa only [Fintype.card_fin] using table_card (X := c.Seed n) a c.H (points a b es))
        (agenda_card (points a b es))
    _ ≤ (2^(348*c.h^2+2*c.h+4))^(points a b es).card := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left htag _
    _ = 2^((points a b es).card*(348*c.h^2+2*c.h+4)) := by
      rw [← pow_mul, Nat.mul_comm _ (points a b es).card]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hp)

end PathPrinting.Blocks.Portal
