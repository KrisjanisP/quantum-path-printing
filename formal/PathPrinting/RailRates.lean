module

public import PathPrinting.RailShort

@[expose] public section
namespace PathPrinting.Hidden
open Adversary
variable {K n D T : ℕ} {hk : K < n} {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    (hK : 16 ≤ K) (hlog : 16 * Nat.log 2 n ≤ K)

include hK hlog

theorem list_quantum (c : Circuit (Request n 2) (Neighbor n) H J (List (Fin n)))
    (h : PrintsLists hk (c.Wins T)) : Real.sqrt ((n:ℝ)*K) ≤ 4608*T := by
  rcases le_total n (64*K) with hn|hn
  · exact long_list_quantum (by omega) hn c h
  · exact (short_list_quantum hK hlog hn c h).trans (by gcongr; norm_num)

theorem list_classical (d : PMF (Tree (Request n 2) (Neighbor n) (List (Fin n)) T))
    (h : PrintsLists hk (Wins d)) : n ≤ 3072*T := by
  rcases le_total n (64*K) with hn|hn
  · exact long_list_classical (by omega) hn d h
  · exact (short_list_classical hK hlog hn d h).trans (by omega)

theorem slots_quantum (hd : 3 ≤ D)
    (c : Circuit (Request n (width D)) (Reply n (width D)) H J (List (Fin n)))
    (h : PrintsSlots hk D (c.Wins T)) : Real.sqrt ((n:ℝ)*D*K) ≤ 9216*T := by
  rcases le_total n (64*K) with hn|hn
  · exact long_slots_quantum (by omega) hn hd c h
  · exact (short_slots_quantum hK hlog hn hd c h).trans (by gcongr; norm_num)

theorem slots_classical (hd : 3 ≤ D)
    (d : PMF (Tree (Request n (width D)) (Reply n (width D)) (List (Fin n)) T))
    (h : PrintsSlots hk D (Wins d)) : n*D ≤ 6144*T := by
  rcases le_total n (64*K) with hn|hn
  · exact long_slots_classical (by omega) hn hd d h
  · exact (short_slots_classical hK hlog hn hd d h).trans (by omega)

end PathPrinting.Hidden
