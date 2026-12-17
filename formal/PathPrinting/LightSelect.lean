module

public import PathPrinting.StageSamples
public import PathPrinting.SortBypass

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow

/-- Rank the live occurrence indices using the first successful
exponent. The comparison-counting implementation fixes the ties. -/
def retain {E : Type} (ω : ℕ → Option E) (n k K : ℕ)
    (a : ℕ → ℕ → ℝ) : Finset ℕ × ℝ :=
  Board.decode (Board.keep ω n k (fun i => Board.scan K (smallAt a i))).1

def Selected {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (N : Net V G.edgeSet) (D ξ q R : ℝ)
    (K n k : ℕ) (ω : ℕ → Option G.edgeSet) (z : Finset ℕ × ℝ) :=
  z.1 ⊆ live ω n ∧ z.1.card = k ∧ max 1 ((p.length:ℝ)-R) ≤ z.2 ∧
    ((p.length:ℝ)-R ≤ lightRate q D ξ*p.length →
      Candidate p N D z.2 ξ q ((2:ℝ)^K) z.1 ω)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
  {p : G.Walk x y} {N : Net V G.edgeSet} {D ξ q R ε ε' : ℝ}
  {n k K : ℕ} {ω : ℕ → Option G.edgeSet} {a : ℕ → ℕ → ℝ}

theorem Tested.enlarge (h : Tested N p ω n K ε a) (he : ε ≤ ε') :
    Tested N p ω n K ε' a := by
  intro i hi e hw hp j hj
  obtain ⟨h₁,h₂⟩ := h i hi e hw hp j hj
  exact ⟨fun r hr => (h₁ r hr).trans he, fun hr => (h₂ hr).trans he⟩

theorem Pool.selected (h : Pool p N D ξ q R ε K n k ω)
    (ht : Tested N p ω n K ε a) :
    Selected p N D ξ q R K n k ω (retain ω n k K a) := by
  obtain ⟨⟨u,hu⟩,hall⟩ := h a ht
  obtain ⟨i,hi,_⟩ := hall u hu
  have hk : 0 < k := hu.2.1 ▸ Finset.card_pos.mpr ⟨i,hi⟩
  have hl : k ≤ (live ω n).card := hu.2.1 ▸ Finset.card_le_card hu.1
  obtain ⟨t,m,hout,htop,hm,hmin⟩ := Board.keep_spec ω n k
    (fun i => Board.scan K (smallAt a i)) (scoreAt K a)
    (by intro j; rw [Board.scan_eq]; rfl) hk hl
  obtain ⟨j,hj,hmin',hbound,hcand⟩ := hall t htop
  have heq := le_antisymm (hmin j hj) (hmin' m hm)
  rw [retain,hout,heq]
  exact ⟨htop.1,htop.2.1,hbound,hcand⟩

end PathPrinting.Electrical
