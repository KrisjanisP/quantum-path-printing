module

public import PathPrinting.WireBound
public import PathPrinting.WireWindows
public import PathPrinting.CrossVertex

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph GraphFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {s t a b x y : V}
    {S : Set V} {F : Set (Sym2 V)} {w : ℕ} {R : ℝ}

theorem Passage.linked (h : Passage G s t S a b) : G.Reachable a b := by
  obtain ⟨p,_⟩ := h.block.ambient.2.1.link h.entry.1 h.exit.1
  exact p.reachable

theorem Passage.cover (h : Passage G s t S a b) (hx : x ∈ S) :
    ∃ F ∈ cabling G a b, x ∈ points F := by
  classical
  have hr : OnRoute G a b x := by change x ∈ {v | OnRoute G a b v}; rwa [h.vertices]
  obtain ⟨y,hy⟩ := (degree_pos_iff_exists_adj _ _).mp (core_pos h.distinct hr)
  obtain ⟨F,⟨hf,he⟩,_⟩ := wire_partition.mp (show s(x,y) ∈ (core G a b).edgeSet from hy)
  exact ⟨F,hf,_,he,by simp⟩

/-- In the ambient graph, avoiding one interior vertex avoids the
entire wire interior. Outside attachments do not create an escape. -/
theorem Passage.avoid (h : Passage G s t S a b) (hf : F ∈ cabling G a b)
    (hx : x ∈ points F) (hy : y ∈ points F \ kept (core G a b) a b)
    {p : G.Walk s t} (hp : p.IsPath) (hn : x ∉ p.support) : y ∉ p.support := by
  have hys : y ∈ S := by
    obtain ⟨e,he,hm⟩ := hy.1
    have hg := (wire_inside hf).2 he
    rw [h.edges] at hg
    exact hg.2 y hm
  obtain ⟨l,q,r,rfl,hl,_,hr⟩ := h.split hp
  intro hm
  simp only [Walk.mem_support_append_iff] at hm
  rcases hm with hm|hm|hm
  · exact hy.2 (Or.inl (hl _ hm hys))
  · have hq := hp.of_append_right.of_append_left
    have he : ∀ e ∈ q.edges, e ∈ (core G a b).edgeSet :=
      fun _ he => core_edge.mpr ⟨q,hq,he⟩
    have hu := (wire_interior (unkept _ a b) hf (hq.transfer he)
      (Or.inl rfl) (Or.inr (Or.inl rfl)) hy.1 hy.2
        (by rwa [Walk.support_transfer])).2 hx
    apply hn
    change x ∈ (q.transfer _ he).support at hu
    simp only [Walk.support_transfer] at hu
    simp [Walk.mem_support_append_iff,hu]
  · exact hy.2 (Or.inr (Or.inl (hr _ hm hys)))

def Eligible (G : SimpleGraph V) (s t : V) (S : Set V) (R : ℝ) (x : V) : Prop :=
  x ∈ S ∧ s ≠ x ∧ t ≠ x ∧ ∃ r, IsResistance (puncture G x) s t r ∧ r ≤ R

theorem Passage.witness (h : Passage G s t S a b) (hw : Bounded (core G s t) w)
    (hx : Eligible G s t S R x) :
    ∃ p : G.Walk s t, (p.IsPath ∧ (p.length : ℝ) ≤ (w+1:ℝ)*R) ∧ x ∉ p.support := by
  obtain ⟨hs,hn,_,r,hr,hR⟩ := hx
  have hst : (puncture G x).Reachable s t := by
    by_contra hu
    have := hr.2.2 (r+1) (resistanceGE_unreachable hu (by linarith [hr.1]))
    linarith
  obtain ⟨p,hp,he⟩ := hst.exists_path_of_dist
  have hd : puncture G x ≤ G := G.deleteEdges_le _
  obtain ⟨q,hq,_⟩ := h.block.onRoute hs
  have hb := hw.rank_distance hd ⟨q,hq,q.start_mem_support⟩ ⟨q,hq,q.end_mem_support⟩ hr
  refine ⟨p.mapLe hd,⟨hp.mapLe hd,?_⟩,by simpa using avoids_pin hn p⟩
  rw [Walk.length_mapLe,he]
  exact hb.trans (mul_le_mul_of_nonneg_left hR (by positivity))

/-- One fixed family suffices before any order is drawn, with
one index per retained vertex and one per open wire. -/
theorem Passage.witnesses (h : Passage G s t S a b) (hw : Bounded (core G s t) w) (R : ℝ) :
    ∃ W : Set (G.Walk s t), W.Finite ∧ W.ncard ≤ 5*w+3 ∧
      (∀ p ∈ W, p.IsPath ∧ (p.length : ℝ) ≤ (w+1:ℝ)*R) ∧
      ∀ x, Eligible G s t S R x → ∃ p ∈ W, x ∉ p.support := by
  let K := kept (core G a b) a b
  let I := K ⊕ cabling G a b
  let B : I → Set V := Sum.elim (fun v => {v.val}) (fun F => points F.val \ K)
  have hK : K.ncard ≤ 2*w+2 := kept_count h.distinct h.linked (h.suppressed hw).rank
  have hi : Nat.card I ≤ 5*w+3 := by
    unfold I
    rw [Nat.card_sum,Nat.card_coe_set_eq,Nat.card_coe_set_eq]
    have := (h.suppressed hw).count
    omega
  have hc : ∀ x, Eligible G s t S R x → ∃ i, x ∈ B i := by
    intro x hx
    by_cases hn : x ∈ K
    · exact ⟨.inl ⟨x,hn⟩,rfl⟩
    obtain ⟨F,hF,hxF⟩ := h.cover hx.1
    exact ⟨.inr ⟨F,hF⟩,hxF,hn⟩
  obtain ⟨W,hW,hn,hp,hf⟩ := group_cover B (Eligible G s t S R)
    (fun p : G.Walk s t => p.IsPath ∧ (p.length : ℝ) ≤ (w+1:ℝ)*R)
    (fun x p => x ∉ p.support) hc (fun _ => h.witness hw) (by
      rintro (v|F) x hx y hy p hp hn
      · have he : x = y := (show x = v.val from hx).trans (show y = v.val from hy).symm
        exact he ▸ hn
      · exact h.avoid F.property hx.1 hy hp.1 hn)
  exact ⟨W,hW,hn.trans hi,hp,hf⟩

end PathPrinting.Blocks
