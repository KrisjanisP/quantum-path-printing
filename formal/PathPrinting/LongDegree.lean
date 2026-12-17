module

public import PathPrinting.LongOrder
public import PathPrinting.Capacity

@[expose] public section
namespace PathPrinting.Hidden

def deg (K u : ℕ) := if K < u then 0 else if u = 0 ∨ u = K then 1 else 2

theorem graph_degree {K n m b : ℕ} (hk : K < n) (hm : 4*m ≤ K) (hK : 0 < K)
    (x : Tape m b) (u : Fin n) : Forest.ports (graph hk hm x) u = deg K u.val := by
  classical
  rw [Forest.ports_eq_degree]
  let f := order (hm.trans hk.le) x
  change (chain K f).degree u = deg K u.val
  have hpos : (f u).val = pos x u.val := order_val _ _ _
  by_cases hout : K < u.val
  · rw [deg, ite_eq_left hout]
    apply (SimpleGraph.degree_eq_zero _ _).mpr
    intro v hv
    have hle := (chain_adj.mp hv).1
    rw [hpos, pos_tail x (by omega)] at hle
    omega
  have hle : (f u).val ≤ K := by
    rw [hpos, pos_limit x hm]
    omega
  let atPos (i : ℕ) (hi : i ≤ K) : Fin n := f.symm ⟨i, hi.trans_lt hk⟩
  have pos_zero : (f u).val = 0 ↔ u.val = 0 := by
    have hf : (f (first hk)).val = 0 := pos_first x
    exact ⟨fun h => congrArg Fin.val (f.injective (Fin.ext (h.trans hf.symm))),
      fun h => hpos.trans (h.symm ▸ pos_first x)⟩
  have pos_last : (f u).val = K ↔ u.val = K := by
    have hl : (f (last hk)).val = K := pos_tail x hm
    exact ⟨fun h => congrArg Fin.val (f.injective (Fin.ext (h.trans hl.symm))),
      fun h => hpos.trans (h.symm ▸ pos_tail x hm)⟩
  by_cases hu0 : u.val = 0
  · rw [deg, ite_eq_right hout, ite_eq_left (Or.inl hu0)]
    have hu := pos_zero.mpr hu0
    let v := atPos 1 (by omega)
    have hv : (f v).val = 1 := by simp [v, atPos]
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨v, chain_adj.mpr ⟨hle, by omega, Or.inl (by omega)⟩, ?_⟩
    intro w hw
    have hw' := (chain_adj.mp hw).2.2
    exact f.injective (Fin.ext (by omega))
  by_cases huK : u.val = K
  · rw [deg, ite_eq_right hout, ite_eq_left (Or.inr huK)]
    have hu := pos_last.mpr huK
    let v := atPos (K-1) (by omega)
    have hv : (f v).val = K-1 := by simp [v, atPos]
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨v, chain_adj.mpr ⟨hle, by omega, Or.inr (by omega)⟩, ?_⟩
    intro w hw
    obtain ⟨_, hwle, hw'⟩ := chain_adj.mp hw
    exact f.injective (Fin.ext (by omega))
  rw [deg, ite_eq_right hout, ite_eq_right (not_or.mpr ⟨hu0, huK⟩)]
  have hlo : 0 < (f u).val := Nat.pos_of_ne_zero (mt pos_zero.mp hu0)
  have hhi : (f u).val < K := lt_of_le_of_ne hle (mt pos_last.mp huK)
  let v := atPos ((f u).val - 1) (by omega)
  let w := atPos ((f u).val + 1) (by omega)
  have hv : (f v).val = (f u).val - 1 := by simp [v, atPos]
  have hw : (f w).val = (f u).val + 1 := by simp [w, atPos]
  have hlow : 1 < (chain K f).degree u := by
    rw [← SimpleGraph.card_neighborSet_eq_degree]
    apply Fintype.one_lt_card_iff.mpr
    refine ⟨⟨v, chain_adj.mpr ⟨hle, by omega, Or.inr (by omega)⟩⟩,
      ⟨w, chain_adj.mpr ⟨hle, by omega, Or.inl (by omega)⟩⟩, ?_⟩
    intro he
    have hvw : v = w := congrArg Subtype.val he
    rw [hvw] at hv
    omega
  have hupp := chain_degree K f u
  omega

end PathPrinting.Hidden
