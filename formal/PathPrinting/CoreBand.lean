module

public import PathPrinting.CoreOrder
public import PathPrinting.Intervals

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {s t a b : V} {S : Set V}
    {p : G.Walk s t} {i j k : ℕ}

theorem initial_index (hp : p.IsPath) (hi : i ≤ p.length) (hj : j ≤ p.length)
    (h : p.getVert i ∈ (p.take j).support) : i ≤ j := by
  obtain ⟨l,he,hl⟩ := Walk.mem_support_iff_exists_getVert.mp h
  rw [Walk.take_getVert] at he
  rw [← hp.getVert_injOn (show min j l ≤ p.length from (min_le_left _ _).trans hj) hi he]
  exact min_le_left _ _

theorem final_index (hp : p.IsPath) (hi : i ≤ p.length) (hj : j ≤ p.length)
    (h : p.getVert i ∈ (p.drop j).support) : j ≤ i := by
  obtain ⟨l,he,hl⟩ := Walk.mem_support_iff_exists_getVert.mp h
  rw [Walk.drop_getVert] at he
  rw [Walk.drop_length] at hl
  rw [← hp.getVert_injOn (show j+l ≤ p.length by omega) hi he]
  exact Nat.le_add_right _ _

/-- In a simple path a closed set contains all vertices between visits. -/
theorem Closed.between (hs : Closed G S) (hp : p.IsPath)
    (hi : p.getVert i ∈ S) (hj : p.getVert j ∈ S)
    (hik : i ≤ k) (hkj : k ≤ j) : p.getVert k ∈ S := by
  have hr : ((p.drop i).take (j-i)).getVert (k-i) = p.getVert k := by
    rw [Walk.take_getVert,Walk.drop_getVert,min_eq_right (by omega),Nat.add_sub_of_le hik]
  have he : (p.drop i).getVert (j-i) ∈ S := by
    rwa [Walk.drop_getVert,Nat.add_sub_of_le (hik.trans hkj)]
  exact hr ▸ hs hi he ((hp.drop i).take (j-i)) _ (Walk.getVert_mem_support _ (k-i))

/-- The vertex interval is closed; the corresponding edge indices are
the half-open interval [i,j). -/
structure Band (p : G.Walk s t) (S : Set V) (a b : V) (i j : ℕ) : Prop where
  passage : Passage G s t S a b
  lt : i < j
  bound : j ≤ p.length
  entry : p.getVert i = a
  exit : p.getVert j = b
  mem : ∀ k ≤ p.length, p.getVert k ∈ S ↔ i ≤ k ∧ k ≤ j

theorem Passage.band [Finite V] (h : Passage G s t S a b) (hp : p.IsPath) :
    ∃ i j, Band p S a b i j := by
  obtain ⟨l,q,r,he,_,_,_⟩ := h.split hp
  let i := l.length
  let j := l.length + q.length
  have hn : q.length ≠ 0 := fun e => h.distinct (Walk.length_eq_zero_iff.mp e).eq
  have hij : i < j := by unfold i j; omega
  have hj : j ≤ p.length := by rw [he]; simp [j]
  have hi := hij.le.trans hj
  have hia : p.getVert i = a := by rw [he,Walk.getVert_append']; simp [i]
  have hjb : p.getVert j = b := by
    rw [he,Walk.append_assoc,Walk.getVert_append',ite_eq_left (by simp [j])]
    simpa [j] using (l.append q).getVert_length
  refine ⟨i,j,h,hij,hj,hia,hjb,?_⟩
  intro k hk
  constructor
  · intro hm
    constructor
    · apply initial_index hp hi hk
      rw [hia]
      exact h.entry.hit h.block.full hm
    · apply final_index hp hj hk
      rw [hjb]
      simpa using h.exit.hit (p := (p.drop k).reverse) h.block.full hm
  · rintro ⟨h₁,h₂⟩
    exact h.block.full.between hp (hia.symm ▸ h.entry.1) (hjb.symm ▸ h.exit.1) h₁ h₂

theorem Band.edge (h : Band p S a b i j) (hk : k < p.length) :
    s(p.getVert k,p.getVert (k+1)) ∈ inside G S ↔ i ≤ k ∧ k < j := by
  rw [inside_mk,and_iff_right (p.adj_getVert_succ hk),h.mem k hk.le,h.mem _ hk]
  omega

end PathPrinting.Blocks
