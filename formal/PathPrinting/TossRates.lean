module

public import PathPrinting.TossRun
public import PathPrinting.MatrixLaw

@[expose] public section
namespace PathPrinting.Hidden.Toss
open Physical
variable {K n T D : ℕ} (hn : 2 ≤ n) (hl : 16*Real.logb 2 n ≤ K) {hk : K < n}

include hn hl

theorem list_bound (s : Toss (Request n 2) (Neighbor n) (Fin n) T)
    (h : PrintsLists hk s.Wins) : n ≤ 3072*T := by
  obtain ⟨d,hd⟩ := s.random_tape
  obtain ⟨hK,hlog⟩ := length_range hn hl
  exact list_classical hK hlog d (hk := hk) (hd.symm ▸ h)

theorem slots_bound (hd : 3 ≤ D)
    (s : Toss (Request n (width D)) (Reply n (width D)) (Fin n) T)
    (h : PrintsSlots hk D s.Wins) : n*D ≤ 6144*T := by
  obtain ⟨d,he⟩ := s.random_tape
  obtain ⟨hK,hlog⟩ := length_range hn hl
  exact slots_classical hK hlog hd d (hk := hk) (he.symm ▸ h)

theorem matrix_bound (s : Toss (Fin n × Fin n) (Word 1) (Fin n) T)
    (h : PrintsMatrix hk s.Wins) : n^2 ≤ 3145728*T := by
  obtain ⟨d,hd⟩ := s.random_tape
  obtain ⟨hK,hlog⟩ := length_range hn hl
  exact matrix_classical hK hlog d (hk := hk) (hd.symm ▸ h)

end PathPrinting.Hidden.Toss
