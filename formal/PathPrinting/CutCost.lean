module

public import PathPrinting.CutChildren
public import PathPrinting.Deficits

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow

variable {V : Type} [Fintype V] {D F : SimpleGraph V} {x y u v : V}
  {p : D.Walk x y} {Z μ ζ : ℝ} {e : D.edgeSet}

/-- Proof-only deficit of the terminal pair. Use zero for a zero-length
child. Disconnected pairs also default to zero, but are never used as
true calls. -/
def reserve (D : SimpleGraph V) (x y : V) : ℝ := by
  classical
  exact if h : ∃ r, IsResistance D x y r then (D.dist x y:ℝ)-Classical.choose h else 0

theorem reserve_eq (h : IsResistance D x y Z) : reserve D x y = (D.dist x y:ℝ)-Z := by
  have hex : ∃ r, IsResistance D x y r := ⟨Z,h⟩
  have hs := Classical.choose_spec hex
  have he := le_antisymm (h.2.2 _ hs.2.1) (hs.2.2 _ h.2.1)
  unfold reserve
  rw [dite_eq_left hex,he]

theorem reserve_self (D : SimpleGraph V) (x : V) : reserve D x x = 0 := by
  unfold reserve
  exact dite_eq_right (by rintro ⟨_,h⟩; exact h.2.1.distinct rfl)

theorem reserve_nonneg (hr : D.Reachable x y) : 0 ≤ reserve D x y := by
  by_cases h : x = y
  · subst y; rw [reserve_self]
  obtain ⟨r,hR,hb⟩ := resistance_le_dist h hr
  rw [reserve_eq hR]
  exact sub_nonneg.mpr hb

theorem reserve_drop {N : Net V D.edgeSet} {z : D.edgeSet → ℝ} {a : V → ℝ}
    (ho : IsOrientation D N) (hz : Electric N x y z) (ha : z = grad N a)
    (hFD : F ≤ D) (hr : F.Reachable u v) :
    reserve F u v ≤ (F.dist u v:ℝ) - (a u-a v) := by
  by_cases h : u = v
  · subst v; simp [reserve_self]
  obtain ⟨r,hR,_⟩ := resistance_le_dist h hr
  obtain ⟨w,hw,_⟩ := (hr.mono hFD).exists_path_of_dist
  obtain ⟨g,hg,_⟩ := exists_electric_le_path D N ho w hw
  have hur := electric_resistance N ho h hg
  have hle : energy g ≤ r := by
    apply hR.2.2
    obtain ⟨f,hf,hb⟩ := hur.2.1
    exact ⟨f,hf,(mul_le_mul_of_nonneg_left (ClockReuse.energy_mono F D f hFD) hur.1.le).trans hb⟩
  rw [reserve_eq hR]
  exact sub_le_sub_left ((voltage_le_subflow_energy N hz a ha hg).trans hle) _

/-- Deficit splits locally. Each child may use a further filtered graph.
The middle edge consumes a nonnegative portion of the parent's loss. -/
theorem reserve_split {L H : SimpleGraph V} (hl : L ≤ D) (hr : H ≤ D)
    (hu : L.Reachable x u) (hv : H.Reachable v y) (adj : D.Adj u v)
    (hs : L.dist x u + 1 + H.dist v y = D.dist x y) :
    reserve L x u + reserve H v y ≤ reserve D x y := by
  have hxy : x ≠ y := by intro he; subst y; rw [dist_self] at hs; omega
  obtain ⟨l⟩ := hu
  obtain ⟨r⟩ := hv
  let w := (l.mapLe hl).append (Walk.cons adj (r.mapLe hr))
  obtain ⟨q,hq,_⟩ := w.reachable.exists_path_of_dist
  obtain ⟨N,ho⟩ := exists_orientation D
  obtain ⟨z,hz,_⟩ := exists_electric_le_path D N ho q hq
  obtain ⟨a,ha⟩ := hz.2
  have hu' := reserve_drop ho hz ha hl l.reachable
  have hv' := reserve_drop ho hz ha hr r.reachable
  have hstep : 0 ≤ 1 - (a u - a v) :=
    dartLoss_nonneg N ho hz a ha ⟨(u,v),adj⟩
  have he := potential_diff_eq_energy hz.1 (fun i => Or.inr (congrFun ha i))
  have hs' : (L.dist x u:ℝ)+1+H.dist v y = D.dist x y := by exact_mod_cast hs
  rw [reserve_eq (electric_resistance N ho hxy hz)]
  linarith only [he,hs',hu',hv',hstep]

theorem backup_reserve (hw : Witness p μ) (hl : 0 < p.length)
    (hbad : ¬ OnOptimum D x y e) (hf : NearEdge D x y ζ e) :
    reserve (D.deleteEdges {e.val}) x y ≤ ζ*p.length := by
  obtain ⟨q,Z,_,_,hq,hZ,hs⟩ := backup_witness hw hl hbad hf
  rw [reserve_eq hZ,← hq.1]
  exact hs

end PathPrinting.Electrical
