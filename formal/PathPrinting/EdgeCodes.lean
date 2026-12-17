module

public import PathPrinting.PairNumber
public import PathPrinting.HashNumeral
public import Mathlib.Data.Nat.Log
public import PathPrinting.NameOrder

@[expose] public section

namespace PathPrinting.Forest

open Hash

variable (V : Type) [Fintype V]

noncomputable def vertexNumber : V ↪ Fin (2^Nat.clog 2 (Fintype.card V)) :=
  (vertexOrder V).toEmbedding.trans
    (Fin.castLEEmb (Nat.le_pow_clog (by decide) (Fintype.card V)))

theorem vertexNumber_fin {n : ℕ} (x : Fin n) : (vertexNumber (Fin n) x).val = x.val :=
  vertexOrder_fin x

def ranks (r : ℕ) : Bits r ≃ Fin (2^r) := numeral r

def padNumber {u : ℕ} (r : ℕ) (h : u ≤ r) : Fin (2^u) ↪ Bits r :=
  (Fin.castLEEmb (Nat.pow_le_pow_right (by decide : 0 < 2) h)).trans
    (ranks r).symm.toEmbedding

theorem padNumber_rank {u : ℕ} (r : ℕ) (h : u ≤ r) (x : Fin (2^u)) :
    (ranks r (padNumber r h x)).val = x.val := by simp [padNumber]

noncomputable def edgeLabels (r : ℕ) (hr : 2 * Nat.clog 2 (Fintype.card V) ≤ r) :
    Sym2 V ↪ Bits r :=
  (pairNumber (vertexNumber V) r hr).trans (ranks r).symm.toEmbedding

theorem edgeLabels_rank (r : ℕ) (hr : 2 * Nat.clog 2 (Fintype.card V) ≤ r) (x y : V) :
    (ranks r (edgeLabels V r hr s(x,y))).val =
      min (vertexNumber V x).val (vertexNumber V y).val +
      2^Nat.clog 2 (Fintype.card V) * max (vertexNumber V x).val (vertexNumber V y).val := by
  simp [edgeLabels,pairNumber_val]

theorem edge_codes (r : ℕ) (hr : 2 * Nat.clog 2 (Fintype.card V) ≤ r) :
    Nonempty (Sym2 V ↪ Bits r) := ⟨edgeLabels V r hr⟩

end PathPrinting.Forest
