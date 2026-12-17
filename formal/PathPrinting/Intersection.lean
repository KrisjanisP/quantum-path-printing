module

public import PathPrinting.Intervals
public import PathPrinting.SideLengths
public import PathPrinting.Exit

@[expose] public section
noncomputable section

namespace PathPrinting.Forest

open SimpleGraph GraphFlow

variable {V : Type} {G : SimpleGraph V} {s t : V}

theorem intersection (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath)
    (v : V) (hv : v ∈ p.support) (S : Set (Sym2 V)) :
    ∃ (a b : V) (w : G.Walk a b), w.IsSubwalk p ∧
      (G.deleteEdges S).Reachable a b ∧
      ∀ z, z ∈ w.support ↔ z ∈ p.support ∧ (G.deleteEdges S).Reachable v z := by
  classical
  let A : Finset ℕ := (Finset.range (p.length+1)).filter
    fun i => (G.deleteEdges S).Reachable v (p.getVert i)
  have hA : A.Nonempty := by
    obtain ⟨i, hi, hib⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    refine ⟨i, ?_⟩
    simp [A, hib, hi, SimpleGraph.Reachable.rfl]
  let i := A.min' hA
  let j := A.max' hA
  have hi : i ∈ A := A.min'_mem hA
  have hj : j ∈ A := A.max'_mem hA
  have hiv : (G.deleteEdges S).Reachable v (p.getVert i) := (Finset.mem_filter.mp hi).2
  have hjv : (G.deleteEdges S).Reachable v (p.getVert j) := (Finset.mem_filter.mp hj).2
  have hjlen : j ≤ p.length := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    omega
  have hij : i ≤ j := A.min'_le j hj
  obtain ⟨w, hw, hwlen⟩ := segment_exists p hij hjlen
  have hreach : (G.deleteEdges S).Reachable (p.getVert i) (p.getVert j) :=
    hiv.symm.trans hjv
  have havoids := (reachable_deleteEdges_iff_path_avoids hG w
    (Walk.isPath_of_isSubwalk hw hp) S).mp hreach
  let wd := w.toDeleteEdges S havoids
  refine ⟨p.getVert i, p.getVert j, w, hw, hreach, ?_⟩
  intro z
  constructor
  · intro hz
    have hzd : z ∈ wd.support := by simpa [wd] using hz
    have hstart : p.getVert i ∈ wd.support := wd.start_mem_support
    exact ⟨hw.support_subset hz, hiv.trans (Walk.reachable_of_mem_support hstart hzd)⟩
  · rintro ⟨hz, hzv⟩
    obtain ⟨k, hk, hklen⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    have hkA : k ∈ A := by
      simp [A, hklen, hk, hzv]
    have hik : i ≤ k := A.min'_le k hkA
    have hkj : k ≤ j := A.le_max' k hkA
    have hkw : k - i ≤ w.length := by rw [hwlen]; omega
    have he := segment_vertex p (forest_dist hG p hp) hij hjlen w hw rfl rfl hkw
    have : w.getVert (k-i) = z := by rw [he, Nat.add_sub_of_le hik, hk]
    exact this ▸ w.getVert_mem_support (k-i)

end PathPrinting.Forest
