module

public import PathPrinting.WireCircuit

@[expose] public section
namespace PathPrinting.Ripple
open Comparison

/-- Instructions are counted once, not once per amplitude or classical
valuation. Each turn still denotes a doubly controlled walk call. -/
structure Bill where
  hadamards : ℕ
  toggles : ℕ
  turns : ℕ
  writes : ℕ
  deriving DecidableEq

def total (b k w : ℕ) : Bill := ⟨k*(2*b),k*(6*b+5),2^k-1,w⟩

def Bill.load (w : ℕ) (r : Bill) : Bill := {r with writes := w + r.writes}

def Stage.bill {b : ℕ} (p : Stage b) (w : ℕ) (r : Bill) : Bill :=
  ⟨2*p.rotations.length + r.hadamards,
    2*p.test.length + p.tag.length + 2 + r.toggles, p.turns + r.turns, w+r.writes⟩

theorem stage_bill (b m k w v : ℕ) :
    (stage b m k).bill w (total b k v) = total b (k+1) (w+v) := by
  have : 0 < 2^k := by positivity
  simp only [Stage.bill,stage,total,wires_length,program_length,pow_succ,Nat.succ_mul]
  congr 1 <;> omega

abbrev Address (b k : ℕ) (I : Type) :=
  Bool × (Fin k → Bool) × (Fin k → Bool) × Label b × I

def bits (b k : ℕ) := 2*k + 2*b + 3

theorem address_card (b k : ℕ) (I : Type) [Fintype I] :
    Fintype.card (Address b k I) = 2^(bits b k) * Fintype.card I := by
  simp only [Address,Label,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [show bits b k = 1 + k + k + (b + (b+1) + 1) by unfold bits; omega]
  simp only [pow_add,pow_one,Nat.mul_assoc]

theorem register_bounds {b k u : ℕ} (hu : 20 ≤ u) (hb : b ≤ 33*u) (hk : k ≤ 32*u)
    {I : Type} [Fintype I] (hi : Fintype.card I ≤ 2^(27*u)) (w : ℕ) :
    Fintype.card (Address b k I) ≤ 2^(158*u) ∧
      (total b k w).hadamards + (total b k w).toggles ≤ 8500*u^2 := by
  constructor
  · rw [address_card]
    apply (Nat.mul_le_mul_left _ hi).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold bits; omega)
  · change k*(2*b) + k*(6*b+5) ≤ _
    rw [← Nat.mul_add]
    have h : 2*b+(6*b+5) ≤ 265*u := by omega
    apply (Nat.mul_le_mul hk h).trans
    rw [show 32*u*(265*u) = 8480*u^2 by ring]
    exact Nat.mul_le_mul_right _ (by decide)

end PathPrinting.Ripple
