module

public import PathPrinting.MatrixRates
public import PathPrinting.RailLaw

@[expose] public section
namespace PathPrinting.Hidden
open Physical Adversary
variable {K n T D : ℕ} {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- All six query rates, for the fixed-budget circuit and tree interfaces.
The common strategy can depend on the public size, pins and exact K. -/
theorem fixed_rates (hn : 2 ≤ n) (hl : 16*Real.logb 2 n ≤ K) (hk : K < n) (hd : 3 ≤ D) :
    (∀ c : Circuit (Request n 2) (Neighbor n) H J (List (Fin n)),
      PrintsLists hk (c.Wins T) → Real.sqrt ((n:ℝ)*K) ≤ 4608*T) ∧
    (∀ d : PMF (Tree (Request n 2) (Neighbor n) (List (Fin n)) T),
      PrintsLists hk (Wins d) → n ≤ 3072*T) ∧
    (∀ c : Circuit (Request n (width D)) (Reply n (width D)) H J (List (Fin n)),
      PrintsSlots hk D (c.Wins T) → Real.sqrt ((n:ℝ)*D*K) ≤ 9216*T) ∧
    (∀ d : PMF (Tree (Request n (width D)) (Reply n (width D)) (List (Fin n)) T),
      PrintsSlots hk D (Wins d) → n*D ≤ 6144*T) ∧
    (∀ c : Circuit (Fin n × Fin n) (Word 1) H J (List (Fin n)),
      PrintsMatrix hk (c.Wins T) → (n:ℝ)*Real.sqrt K ≤ 6967296*T) ∧
    (∀ d : PMF (Tree (Fin n × Fin n) (Word 1) (List (Fin n)) T),
      PrintsMatrix hk (Wins d) → n^2 ≤ 3145728*T) := by
  obtain ⟨l₁,l₂,s₁,s₂⟩ := list_rates (T := T) (H := H) (J := J) hn hl hk hd
  obtain ⟨hK,hlog⟩ := length_range hn hl
  exact ⟨l₁,l₂,s₁,s₂,matrix_quantum hK hlog,matrix_classical hK hlog⟩

end PathPrinting.Hidden
