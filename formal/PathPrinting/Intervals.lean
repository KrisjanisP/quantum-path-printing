module

public import PathPrinting.MarkedPath

@[expose] public section
namespace PathPrinting.GraphFlow
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x y : V}

theorem prefix_dist (p : G.Walk x y) (hp : p.length = G.dist x y)
    {i : ℕ} (hi : i ≤ p.length) : G.dist x (p.getVert i) = i := by
  have h := length_eq_dist_of_subwalk hp (p.isSubwalk_take i)
  simpa [Walk.take_length, Nat.min_eq_left hi] using h.symm

theorem subwalk_indices (p : G.Walk x y) {a b : V} (w : G.Walk a b)
    (hw : w.IsSubwalk p) :
    ∃ i j : ℕ, i ≤ j ∧ j ≤ p.length ∧ p.getVert i = a ∧
      p.getVert j = b ∧ w.length = j - i := by
  obtain ⟨l, r, h⟩ := hw
  refine ⟨l.length, l.length + w.length, by omega, ?_, ?_, ?_, by omega⟩
  · rw [h]
    simp
  · rw [h, Walk.getVert_append', Walk.getVert_append']
    simp
  · rw [h, Walk.getVert_append]
    simp

theorem segment_exists (p : G.Walk x y) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    ∃ w : G.Walk (p.getVert i) (p.getVert j), w.IsSubwalk p ∧ w.length = j - i := by
  have he : (p.drop i).getVert (j - i) = p.getVert j := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hij]
  refine ⟨((p.drop i).take (j - i)).copy rfl he, ?_, ?_⟩
  · simpa using (((p.drop i).isSubwalk_take (j - i)).trans (p.isSubwalk_drop i)).copy rfl he rfl rfl
  · simp only [Walk.length_copy, Walk.take_length, Walk.drop_length]
    exact Nat.min_eq_left (by omega)

theorem segment_vertex (p : G.Walk x y) (hp : p.length = G.dist x y)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length)
    {a b : V} (w : G.Walk a b) (hw : w.IsSubwalk p)
    (ha : p.getVert i = a) (hb : p.getVert j = b)
    {k : ℕ} (hk : k ≤ w.length) : w.getVert k = p.getVert (i + k) := by
  have _ := hb
  obtain ⟨l, r, h⟩ := hw
  have hl : l.length ≤ p.length := by rw [h]; simp; omega
  have hstart : p.getVert l.length = a := by
    rw [h, Walk.getVert_append', Walk.getVert_append']
    simp
  have hi : i ≤ p.length := le_trans hij hj
  have hidx : l.length = i := by
    have h₁ := prefix_dist p hp hl
    have h₂ := prefix_dist p hp hi
    rw [hstart] at h₁
    rw [ha] at h₂
    omega
  rw [← hidx, h, Walk.getVert_append', Walk.getVert_append']
  by_cases hk0 : k = 0
  · subst k
    simp
  · have hnot : ¬ l.length + k ≤ l.length := by omega
    have hin : l.length + k ≤ l.length + w.length := by omega
    simp [hnot, hin]

theorem edge_index (w : G.Walk x y) {e : Sym2 V} (he : e ∈ w.edges) :
    ∃ k : ℕ, k < w.length ∧ s(w.getVert k, w.getVert (k + 1)) = e := by
  induction w with
  | nil => simp at he
  | @cons u v z h w ih =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · refine ⟨0, by simp, ?_⟩
      simpa using he.symm
    · obtain ⟨k, hk, hke⟩ := ih he
      refine ⟨k + 1, by simp only [Walk.length_cons]; omega, ?_⟩
      simpa [Nat.add_assoc] using hke

end PathPrinting.GraphFlow
