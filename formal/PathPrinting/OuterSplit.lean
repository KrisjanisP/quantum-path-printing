module

public import PathPrinting.PortalPublic
public import PathPrinting.BallPrint

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open SimpleGraph Kruskal Locality Balls

def fraction (w : ℕ) : ℝ := (7/10)/((w:ℝ)+1)

theorem fraction_ok (w : ℕ) : 0 < fraction w ∧ fraction w ≤ 1 := by
  have hd : 0 < (w:ℝ)+1 := by positivity
  have hw : 0 ≤ (w:ℝ) := Nat.cast_nonneg w
  unfold fraction
  exact ⟨div_pos (by norm_num) hd, (div_le_iff₀ hd).2 (by linarith)⟩

theorem split {V : Type} [Fintype V] {G : SimpleGraph V} {s t a b : V}
    {p : G.Walk s t} {w : ℕ} (hp : p.length = G.dist s t) (I : Span p.length)
    (h : Balanced G (p.getVert I.left) (p.getVert I.right) w (a,b)) :
    ∃ r u, I.left ≤ r ∧ r < u ∧ u ≤ I.right ∧ p.getVert r = a ∧ p.getVert u = b ∧
      ((r-I.left:ℕ):ℝ) ≤ (1-fraction w/2)*I.len ∧
      ((I.right-u:ℕ):ℝ) ≤ (1-fraction w/2)*I.len := by
  have hj : I.left + I.len = I.right := Nat.add_sub_of_le I.lt.le
  have hn : I.len ≤ p.length - I.left := by
    have := I.bound
    omega
  have he : (p.drop I.left).getVert I.len = p.getVert I.right := by
    rw [Walk.drop_getVert, hj]
  let q := ((p.drop I.left).take I.len).copy rfl he
  have hq : q.IsSubwalk p := by
    simpa [q] using
      (((p.drop I.left).isSubwalk_take I.len).trans (p.isSubwalk_drop I.left)).copy rfl he rfl rfl
  have hl : q.length = I.len := by
    simp only [q, Walk.length_copy, Walk.take_length, Walk.drop_length, Nat.min_eq_left hn]
  have get (k : ℕ) (hk : k ≤ q.length) : q.getVert k = p.getVert (I.left+k) := by
    have hk' : k ≤ I.len := hl ▸ hk
    simp only [q, Walk.getVert_copy, Walk.take_getVert, Nat.min_eq_right hk', Walk.drop_getVert]
  obtain ⟨r,u,hru,hu,hrv,huv,hr,ht⟩ := h.order q (length_eq_dist_of_subwalk hp hq)
  have hf : fraction w/2 = (7/20)/((w:ℝ)+1) := by unfold fraction; ring
  refine ⟨I.left+r, I.left+u, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · exact (get r (hru.le.trans hu)).symm.trans hrv
  · exact (get u hu).symm.trans huv
  · rw [show I.left+r-I.left = r by omega, hf, ← hl]
    exact hr
  · rw [show I.right-(I.left+u) = q.length-u by omega, hf, ← hl]
    exact ht

theorem length {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
    {i j : ℕ} (hp : p.length = G.dist s t) (h : i ≤ j)
    (hj : j ≤ p.length) : G.dist (p.getVert i) (p.getVert j) = j-i := by
  obtain ⟨q,hq,hl⟩ := GraphFlow.segment_exists p h hj
  exact (length_eq_dist_of_subwalk hp hq).symm.trans hl

end PathPrinting.Blocks.Outer
