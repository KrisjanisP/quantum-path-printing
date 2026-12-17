module

public import PathPrinting.CrossVertex

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
    {L : ℝ} {Q p : G.Walk x y} {i j : ℕ}

/-- Every short simple route, not only an optimum, passes both
boundaries in order. A reversed pair would give a short splice. -/
theorem Stop.ordered (hi : Stop G x y (Q.getVert i) L) (hj : Stop G x y (Q.getVert j) L)
    (hL : 0 < L) (hQ : Q.IsPath) (hl : (Q.length : ℝ) ≤ L)
    (hij : i < j) (hjQ : j ≤ Q.length)
    (hp : p.IsPath) (hpL : (p.length : ℝ) ≤ L) :
    ∃ r s, r < s ∧ s ≤ p.length ∧ p.getVert r = Q.getVert i ∧ p.getVert s = Q.getVert j := by
  have hpl : (p.length : ℝ) ≤ 2*L := by linarith
  obtain ⟨r,hr,hr'⟩ := Walk.mem_support_iff_exists_getVert.mp (hi.hit hL p hpl)
  obtain ⟨s,hs,hs'⟩ := Walk.mem_support_iff_exists_getVert.mp (hj.hit hL p hpl)
  refine ⟨r,s,?_,hs',hr,hs⟩
  let l := (p.take s).copy rfl hs
  have hl' : l.length ≤ p.length := by
    unfold l
    rw [Walk.length_copy,Walk.take_length]
    exact min_le_right _ _
  have hu : (Q.drop j).length ≤ Q.length := by simp [Walk.drop_length]
  have hm := hi.hit hL (l.append (Q.drop j)) (by
    rw [Walk.length_append,Nat.cast_add]
    linarith [show (l.length : ℝ) ≤ p.length by exact_mod_cast hl',
      show ((Q.drop j).length : ℝ) ≤ Q.length by exact_mod_cast hu])
  rw [Walk.mem_support_append_iff] at hm
  have ha := hm.resolve_right fun h => hij.not_ge (final_index hQ (hij.le.trans hjQ) hjQ h)
  have hle : r ≤ s := initial_index hp hr' hs' (by
    rw [hr]
    simpa only [l,Walk.support_copy] using ha)
  exact hle.lt_of_ne (fun he => hij.ne
    (hQ.getVert_injOn (hij.le.trans hjQ) hjQ (by rw [← hr,← hs,he])))

end PathPrinting.Blocks
