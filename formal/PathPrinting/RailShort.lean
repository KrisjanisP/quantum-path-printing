module

public import PathPrinting.RailModel
public import PathPrinting.RailRoom

@[expose] public section
namespace PathPrinting.Hidden
open Adversary
variable {K n D T : ℕ} {hk : K < n} {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    (hK : 16 ≤ K) (hlog : 16 * Nat.log 2 n ≤ K) (hn : 64*K ≤ n)

include hK hlog hn

theorem Rail.layout (hk : K < n) :
    ∃ r q, Nonempty (Rail.Chart hk r q) ∧ 0 < q ∧ n ≤ 32*r*q ∧ K ≤ 2*q := by
  obtain ⟨r,q,h,hr,hq,hh,hl,hc,hnr,hkq⟩ := Rail.room hK hlog hn
  exact ⟨r,q,Rail.chart_exists hk hr hh hl hc,hq,hnr,hkq⟩

theorem short_list_quantum (c : Circuit (Request n 2) (Neighbor n) H J (List (Fin n)))
    (h : PrintsLists hk (c.Wins T)) : Real.sqrt ((n:ℝ)*K) ≤ 1152*T := by
  obtain ⟨r,q,⟨g⟩,hq,hr,hl⟩ := Rail.layout hK hlog hn hk
  simpa using Rail.slot_scale hr hl (by decide : 1 ≤ 3*1) (g.list_quantum hq c h)

theorem short_list_classical (d : PMF (Tree (Request n 2) (Neighbor n) (List (Fin n)) T))
    (h : PrintsLists hk (Wins d)) : n ≤ 576*T := by
  obtain ⟨r,q,⟨g⟩,hq,hr,_⟩ := Rail.layout hK hlog hn hk
  simpa using Rail.slot_classical_scale hr (by decide : 1 ≤ 3*1) (g.list_classical hq d h)

theorem short_slots_quantum (hd : 3 ≤ D)
    (c : Circuit (Request n (width D)) (Reply n (width D)) H J (List (Fin n)))
    (h : PrintsSlots hk D (c.Wins T)) : Real.sqrt ((n:ℝ)*D*K) ≤ 1152*T := by
  obtain ⟨r,q,⟨g⟩,hq,hr,hl⟩ := Rail.layout hK hlog hn hk
  exact Rail.slot_scale hr hl (by omega : D ≤ 3*(D/2)) (g.slots_quantum hq (Rail.Banks.slots hd) c h)

theorem short_slots_classical (hd : 3 ≤ D)
    (d : PMF (Tree (Request n (width D)) (Reply n (width D)) (List (Fin n)) T))
    (h : PrintsSlots hk D (Wins d)) : n*D ≤ 576*T := by
  obtain ⟨r,q,⟨g⟩,hq,hr,_⟩ := Rail.layout hK hlog hn hk
  exact Rail.slot_classical_scale hr (by omega : D ≤ 3*(D/2))
    (g.slots_classical hq (Rail.Banks.slots hd) d h)

end PathPrinting.Hidden
