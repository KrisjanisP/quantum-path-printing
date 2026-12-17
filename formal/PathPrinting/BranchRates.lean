module

public import PathPrinting.BranchLaw
public import PathPrinting.MatrixLaw

@[expose] public section
namespace PathPrinting.Deferred.Press
open Physical Hidden
variable {K n T D : ℕ} (hn : 2 ≤ n) (hl : 16*Real.logb 2 n ≤ K) {hk : K < n}
    {H B C : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Fintype B]

include hn hl

theorem list_bound (p : Press (Request n 2) (Neighbor n) H B C (Fin n))
    (h : PrintsLists hk (p.Wins T)) : Real.sqrt ((n:ℝ)*K) ≤ 4608*T := by
  obtain ⟨hK,hlog⟩ := length_range hn hl
  exact list_quantum hK hlog (p.circuit T) (hk := hk) ((p.wins_eq T).symm ▸ h)

theorem slots_bound (hd : 3 ≤ D)
    (p : Press (Request n (width D)) (Reply n (width D)) H B C (Fin n))
    (h : PrintsSlots hk D (p.Wins T)) : Real.sqrt ((n:ℝ)*D*K) ≤ 9216*T := by
  obtain ⟨hK,hlog⟩ := length_range hn hl
  exact slots_quantum hK hlog hd (p.circuit T) (hk := hk) ((p.wins_eq T).symm ▸ h)

theorem matrix_bound (p : Press (Fin n × Fin n) (Word 1) H B C (Fin n))
    (h : PrintsMatrix hk (p.Wins T)) : (n:ℝ)*Real.sqrt K ≤ 6967296*T := by
  obtain ⟨hK,hlog⟩ := length_range hn hl
  exact matrix_quantum hK hlog (p.circuit T) (hk := hk) ((p.wins_eq T).symm ▸ h)

end PathPrinting.Deferred.Press
