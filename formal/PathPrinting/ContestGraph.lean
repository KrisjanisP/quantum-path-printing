module

public import PathPrinting.ContestFlow
public import PathPrinting.OrientPath

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Flow GraphFlow

variable {V : Type} [Fintype V] {D : SimpleGraph V} {x y : V}
  {p q : D.Walk x y} {e f : D.edgeSet} {ζ η Z : ℝ}

def NearEdge (D : SimpleGraph V) (x y : V) (ζ : ℝ) (e : D.edgeSet) :=
  ResistanceGE (D.deleteEdges {e.val}) x y ((1-ζ)*D.dist x y)

def Significant (D : SimpleGraph V) (x y : V) (ζ Z : ℝ) :=
  5*ζ*D.dist x y < (D.dist x y:ℝ)-Z

omit [Fintype V] in
theorem Significant.of_rate (hp : p.length = D.dist x y) (hl : 0 < p.length)
    (hη : 5*ζ < η) (hgap : η*p.length ≤ (p.length:ℝ)-Z) : Significant D x y ζ Z := by
  unfold Significant
  rw [← hp]
  exact (mul_lt_mul_of_pos_right hη (by exact_mod_cast hl : (0:ℝ) < p.length)).trans_le hgap

/-- Avoiding an edge that no optimum uses constrains the distance
between any two path flows. Their difference is itself a circulation,
so no enumeration of the cycles in their symmetric difference is needed. -/
theorem compulsory (hxy : x ≠ y) (hz : ζ < 1)
    (hZ : IsResistance D x y Z) (hgap : Significant D x y ζ Z)
    (he : NearEdge D x y ζ e) (hf : NearEdge D x y ζ f)
    (hs : OnOptimum D x y e) (hbad : ¬ OnOptimum D x y f)
    (hq : q.length = D.dist x y) : e.val ∈ q.edges := by
  by_contra hn
  obtain ⟨p,hp,hem⟩ := hs
  have hd : 0 < (D.dist x y:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero
      (dist_ne_zero_iff_ne_and_reachable.mpr ⟨hxy,p.reachable⟩)
  have hpos := mul_pos (sub_pos.mpr hz) hd
  obtain ⟨N,ho⟩ := exists_orientation D
  obtain ⟨a,ha,hae,has,hav⟩ := exists_path_flow D N ho p (p.isPath_of_length_eq_dist hp)
  obtain ⟨b,hb,hbe,hbs,_⟩ := exists_path_flow D N ho q (q.isPath_of_length_eq_dist hq)
  have haf : a f = 0 := by_contra fun h => hbad ⟨p,hp,(has f).mp h⟩
  have hbf : b f = 0 := by_contra fun h => hbad ⟨q,hq,(hbs f).mp h⟩
  have hbe' : b e = 0 := by_contra fun h => hn ((hbs e).mp h)
  rw [hp] at hae
  rw [hq] at hbe
  have hdiff := common_avoidance ha hb hae hbe haf hbf (z := ζ*D.dist x y) (by
    intro t ht ht0
    have := (resistanceGE_delete_iff D N ho hxy hpos f).mp hf t ht ht0
    linarith)
  obtain ⟨F,hF⟩ := exists_electric ha
  obtain ⟨t,ht,ht0,hc⟩ := cancel_step hF ha hb
    ((hav e).resolve_left ((has e).mpr hem)) hbe'
  have hlo := (resistanceGE_delete_iff D N ho hxy hpos e).mp he t ht ht0
  have hle := hZ.2.2 _ (electric_resistance N ho hxy hF).2.1
  unfold Significant at hgap
  linarith only [hgap,hlo,hc,hle,hdiff]

end PathPrinting.Electrical
