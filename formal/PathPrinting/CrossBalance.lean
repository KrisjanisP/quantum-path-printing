module

public import PathPrinting.CrossAfter
public import PathPrinting.CrossOhms

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph GraphFlow
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
    {Q : G.Walk x y} {i j k : ℕ} {L R : ℝ} {f : V → ℝ}

/-- The voltage comparison pays for a fixed fraction of the parent
resistance on each side, even if the crossing is at an endpoint. -/
theorem Crossing.balance (h : Crossing Q f L i k j) (hf : Potential G x y f)
    (hR : IsResistance G x y R) :
    ∃ A B, IsResistance G x (Q.getVert j) A ∧ IsResistance G (Q.getVert i) y B ∧
      (7/20)*R ≤ A ∧ (7/20)*R ≤ B ∧ A ≤ (G.dist x (Q.getVert j) : ℝ) ∧
      B ≤ (G.dist (Q.getVert i) y : ℝ) := by
  obtain ⟨hl,hr⟩ := h.voltage hf
  have hj : x ≠ Q.getVert j := fun e => by rw [← e,hf.left] at hr; norm_num at hr
  have hi : Q.getVert i ≠ y := fun e => by rw [e,hf.right] at hl; norm_num at hl
  obtain ⟨A,ha,ha'⟩ := resistance_le_dist hj (Q.take j).reachable
  obtain ⟨B,hb,hb'⟩ := resistance_le_dist hi (Q.drop i).reachable
  refine ⟨A,B,ha,hb,?_,?_,ha',hb'⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith [hf.left] : 7/20 ≤ f x - f (Q.getVert j))
      hR.1.le).trans (drop_le_resistance hf.minimal hf.left hf.right hR ha)
  · exact (mul_le_mul_of_nonneg_right (by linarith [hf.right] : 7/20 ≤ f (Q.getVert i) - f y)
      hR.1.le).trans (drop_le_resistance hf.minimal hf.left hf.right hR hb)

theorem Crossing.distance (h : Crossing Q f L i k j) (hf : Potential G x y f)
    (hR : IsResistance G x y R) :
    (7/20)*R ≤ (G.dist x (Q.getVert j) : ℝ) ∧ (7/20)*R ≤ (G.dist (Q.getVert i) y : ℝ) := by
  obtain ⟨_,_,_,_,ha,hb,ha',hb'⟩ := h.balance hf hR
  exact ⟨ha.trans ha',hb.trans hb'⟩

end PathPrinting.Blocks
