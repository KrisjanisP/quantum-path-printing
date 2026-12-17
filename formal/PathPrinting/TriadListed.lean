module

public import PathPrinting.TriadAccum
public import PathPrinting.TriadPrice

@[expose] public section
namespace PathPrinting.Blocks.Triad
open Thin

variable {k e h d : ℕ}

theorem event_iff {I : Type} (k : ℕ) (idx : I × Fin d → ℕ) (z : Seed k) (i : I) :
    event k idx z i = true ↔ ∀ j, answer k z (idx (i,j)) = 0 := by
  rw [event,unhit,decide_eq_true_iff]
  simp only [answer,bitSign,sign]
  apply forall_congr'
  intro j
  split <;> simp_all
  norm_num

def script (k h d : ℕ) (z : Seed k) : Script k (3*h) d :=
  maskScript (circuit k (3*h) z) d

theorem script_price (k h d : ℕ) (z : Seed k) :
    (script k h d z).length ≤ layerPrice k h d := by
  rw [script,script_length,layerPrice]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (length_le (first k z) (second k z) _))) _

theorem mask_run {I : Type} (k : ℕ) (z : Seed k) (idx : I × Fin d → ℕ) (i : I)
    (p : Fin d → Addr (3*h)) (hi : ∀ j, idx (i,j) = (p j).val) (t : B) :
    execute (script k h d z) p (0,0,0,0,0,t) =
      (0,0,0,0,0,t+digit (event k idx z i)) := by
  have h := script_run (circuit k (3*h) z) p t (fun j => answer k z (idx (i,j)))
    (fun j v => by rw [hi]; exact circuit_run _ _ _ _)
  have he : digit (event k idx z i) =
      if ∀ j, answer k z (idx (i,j)) = 0 then 1 else 0 := by
    change (if event k idx z i then (1:B) else 0) = _
    simp only [event_iff]
  rw [he]
  exact h

/-- The two h-bit names are the only variable inputs besides the
working wires. A query reads taps of these names and literals. -/
abbrev Register (k h d : ℕ) := (Addr h × Addr h) × Bundle k (3*h) d

theorem register_card (k h d : ℕ) :
    Fintype.card (Register k h d) = 2^layerBits k h d := by
  simp only [Register,Addr,Bundle,Vector,Hash.Bits,Line,B,Fintype.card_prod,
    Fintype.card_pi_const,Fintype.card_fin,ZMod.card,layerBits,two_mul h,pow_add,pow_one]

end PathPrinting.Blocks.Triad
