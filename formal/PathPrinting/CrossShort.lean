module

public import PathPrinting.CrossBalance
public import PathPrinting.WireBound

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph GraphFlow
variable {V : Type*} [Fintype V] {G D : SimpleGraph V} {s t x y : V}
    {Q p : D.Walk x y} {i j k w : ℕ} {L R B : ℝ} {f : V → ℝ}

theorem Crossing.distinct (h : Crossing Q f L i k j) : x ≠ y := by
  intro he
  have hz := (h.simple.nil_iff_eq.mpr he).length_eq_zero
  exact (h.right.trans_le h.bound).not_ge (by omega)

/-- Convert the two resistance inequalities into positions on the
chosen shortest path. The path giving the crossing may be longer. -/
theorem Crossing.contract (h : Crossing Q f L i k j) (hf : Potential D x y f)
    (hR : IsResistance D x y R) (hB : 0 < B) (hd : (D.dist x y : ℝ) ≤ B*R)
    (hp : p.length = D.dist x y) :
    ∃ r u, r < u ∧ u ≤ p.length ∧ p.getVert r = Q.getVert i ∧ p.getVert u = Q.getVert j ∧
      (r : ℝ) ≤ (1-(7/20)/B)*p.length ∧ ((p.length-u : ℕ) : ℝ) ≤ (1-(7/20)/B)*p.length := by
  obtain ⟨r,u,hru,hu,hrx,huy⟩ := h.order hp
  obtain ⟨ha,hb⟩ := h.distance hf hR
  rw [← huy,prefix_dist p hp hu] at ha
  have hdrop := dist_le (p.drop r)
  rw [Walk.drop_length,hrx] at hdrop
  have htail := hb.trans (Nat.cast_le.mpr hdrop)
  rw [Nat.cast_sub (hru.le.trans hu)] at htail
  rw [← hp] at hd
  have hs : (7/20)/B*p.length ≤ (7/20)*R := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hB]
    linarith [mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 7/20)]
  refine ⟨r,u,hru,hu,hrx,huy,by linarith,?_⟩
  rw [Nat.cast_sub hu]
  linarith

/-- Balance for an arbitrary surviving pair of original core vertices,
with any factor B at least w+1. -/
theorem Bounded.crossing (hw : Bounded (core G s t) w) (hd : D ≤ G)
    (hx : OnRoute G s t x) (hy : OnRoute G s t y) (hB : (w:ℝ)+1 ≤ B)
    (h : Crossing Q f L i k j) (hf : Potential D x y f) (hp : p.length = D.dist x y) :
    ∃ r u, r < u ∧ u ≤ p.length ∧ p.getVert r = Q.getVert i ∧ p.getVert u = Q.getVert j ∧
      (r : ℝ) ≤ (1-(7/20)/B)*p.length ∧ ((p.length-u : ℕ) : ℝ) ≤ (1-(7/20)/B)*p.length := by
  obtain ⟨_,hr,_,he⟩ := hw.distance hd hx hy h.distinct Q.reachable
  exact h.contract hf hr (lt_of_lt_of_le (by positivity) hB)
    (he.trans (mul_le_mul_of_nonneg_right hB hr.1.le)) hp

end PathPrinting.Blocks
