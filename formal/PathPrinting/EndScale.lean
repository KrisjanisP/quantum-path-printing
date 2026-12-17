module

public import PathPrinting.RemovedEnergy
public import PathPrinting.BatchMarks

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
  {N : Net V G.edgeSet} {e : G.edgeSet} {F t z : G.edgeSet → ℝ}

/-- The interval for a forward ternary unit flow. -/
theorem bypass_interval_forward (hN : IsOrientation G N)
    (ht : UnitFlow N x y t) (hte : t e = 1)
    (hternary : ∀ i, t i = 0 ∨ t i = 1 ∨ t i = -1)
    (hF : Electric N x y F) (hz : UnitFlow N x y z) (hze : z e = 0) :
    ∃ a : ℝ, IsResistance (G.deleteEdges {e.val}) (N.tail e) (N.head e) a ∧
      1 / (1 + a) ≤ energy t - energy F ∧ 1 + a ≤ energy z + energy t := by
  obtain ⟨g, u, hg⟩ := exists_deleted_bypass ht hte hz hze
  obtain ⟨p, hp⟩ := hF.2
  have hres := removed_resistance hN (endpoints_ne hN e) hg
  refine ⟨energy g, hres, bypass_lower hF.1 hp hg ht hte, ?_⟩
  have hd := reroute_deleted hF.1 hp hg
  have hu := bypass_upper hF.1 hp hg ht hte hternary
  linarith [deleted_residual hd hz hze, energy_nonneg (fun i => z i - reroute F e g i)]

/-- A path edge and an avoiding terminal flow give a finite bypass interval. -/
theorem bypass_interval (hN : IsOrientation G N) (p : G.Walk x y)
    (hp : p.IsPath) (he : e.val ∈ p.edges)
    (hF : Electric N x y F) (hz : UnitFlow N x y z) (hze : z e = 0) :
    ∃ a : ℝ, IsResistance (G.deleteEdges {e.val}) (N.tail e) (N.head e) a ∧
      1 / (1 + a) ≤ (p.length : ℝ) - energy F ∧
      1 + a ≤ energy z + p.length := by
  obtain ⟨t, ht, henergy, hs, hv⟩ := exists_path_flow G N hN p hp
  have hte : t e = 1 ∨ t e = -1 := (hv e).resolve_left ((hs e).mpr he)
  rcases hte with hte | hte
  · simpa only [henergy] using bypass_interval_forward hN ht hte hv hF hz hze
  · have hternary : ∀ i, (-t) i = 0 ∨ (-t) i = 1 ∨ (-t) i = -1 := by
      intro i
      rcases hv i with h | h | h <;> simp [h]
    have h := bypass_interval_forward hN (unitFlow_reverse ht)
      (show (-t) e = 1 by simp [hte]) hternary (electric_reverse hF)
      (unitFlow_reverse hz) (show (-z) e = 0 by simp [hze])
    simpa only [energy_neg, henergy] using h

end PathPrinting.Electrical
