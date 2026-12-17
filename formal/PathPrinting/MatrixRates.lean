module

public import PathPrinting.BraidLaw
public import PathPrinting.SpanModel

@[expose] public section
namespace PathPrinting.Hidden
open Physical Adversary
variable {K n T : ℕ} {hk : K < n}
    {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    (hK : 16 ≤ K) (hlog : 16 * Nat.log 2 n ≤ K)

include hK hlog

theorem matrix_quantum (c : Circuit (Fin n × Fin n) (Word 1) H J (List (Fin n)))
    (h : PrintsMatrix hk (c.Wins T)) : (n:ℝ)*Real.sqrt K ≤ 6967296*T := by
  rcases le_total n (64*K) with hn|hn
  · exact (long_matrix_quantum (by omega) hn c h).trans (by gcongr; norm_num)
  · exact short_matrix_quantum hK hlog hn c h

theorem matrix_classical (d : PMF (Tree (Fin n × Fin n) (Word 1) (List (Fin n)) T))
    (h : PrintsMatrix hk (Wins d)) : n^2 ≤ 3145728*T := by
  rcases le_total n (64*K) with hn|hn
  · exact long_matrix_classical (by omega) hn d h
  · exact (short_matrix_classical hK hlog hn d h).trans (by omega)

end PathPrinting.Hidden
