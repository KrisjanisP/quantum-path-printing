module

public import PathPrinting.OneDeletion
public import PathPrinting.Promise

@[expose] public section
noncomputable section
namespace PathPrinting

namespace Flow
variable {V E : Type*} [Fintype E] {N : Net V E} {x y : V}
  {e : E} {g F z : E → ℝ} {p : V → ℝ}

theorem Deleted.le (hg : Deleted N x y e g p) (hz : UnitFlow N x y z) (he : z e = 0) :
    energy g ≤ energy z := by
  rw [deleted_residual hg hz he]
  exact le_add_of_nonneg_right (energy_nonneg _)

theorem minimize_away (e : E) (hz : UnitFlow N x y z) (he : z e = 0) :
    ∃ g p, Deleted N x y e g p ∧ energy g ≤ energy z := by
  obtain ⟨g,hg,h0,p,hp⟩ := exists_electric_deleted e hz he
  have hm : Deleted N x y e g p := ⟨hg,h0,hp⟩
  exact ⟨g,p,hm,hm.le hz he⟩

/-- Pair the original electric flow against the full new gradient.
The single omitted product accounts for the entire energy increase. -/
theorem Deleted.increment (hg : Deleted N x y e g p) (hf : Electric N x y F) :
    F e * grad N p e = energy g - energy F := by
  classical
  obtain ⟨q,hq⟩ := hf.2
  have hpair : ∑ i, F i * g i = energy F := by
    simp_rw [mul_comm (F _) (g _)]
    conv_lhs => rw [hq]
    rw [hg.1 q]
    exact potential_diff_eq_energy hf.1 (fun i => Or.inr (congrFun hq i))
  have hid : ∑ i, F i * grad N p i = ∑ i, (F i * g i +
      if i = e then F e * grad N p e else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = e
    · subst i; simp [hg.2.1]
    · simp [hi,hg.2.2 i hi]
  rw [hf.1 p,← deleted_energy hg,Finset.sum_add_distrib,hpair] at hid
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hid
  linarith

end Flow

namespace GraphFlow
open Flow

theorem removed_resistance {V : Type*} [Fintype V] {D : SimpleGraph V}
    {N : Net V D.edgeSet} {x y : V} {e : D.edgeSet} {g : D.edgeSet → ℝ} {p : V → ℝ}
    (ho : IsOrientation D N) (hne : x ≠ y) (hg : Deleted N x y e g p) :
    IsResistance (D.deleteEdges {e.val}) x y (energy g) := by
  have hr := energy_pos hg.1 hne
  refine ⟨hr,(resistanceGE_delete_iff D N ho hne hr e).mpr (fun _ => hg.le),?_⟩
  intro L hL
  by_cases h : 0 < L
  · exact (resistanceGE_delete_iff D N ho hne h e).mp hL g hg.1 hg.2.1
  · linarith

end GraphFlow
end PathPrinting
