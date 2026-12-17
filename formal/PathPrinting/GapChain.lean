module

public import PathPrinting.FirstMark
public import PathPrinting.RampJoin
public import PathPrinting.RampEnergy
public import PathPrinting.CountScalar

@[expose] public section
noncomputable section
namespace PathPrinting.GraphFlow
open SimpleGraph Flow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
attribute [local instance] Classical.propDecidable

def vertices (p : G.Walk x y) : Set V := {z | z ∈ p.support}

omit [Fintype V] in
lemma vertices_cut {u v : V} (l : G.Walk x u) (h : G.Adj u v) (r : G.Walk v y) :
    vertices (l.append (Walk.cons h r)) = vertices l ∪ vertices r := by
  ext z
  simp only [vertices, Set.mem_ofPred, Set.mem_union, Walk.support_append,
    Walk.support_cons, List.tail_cons, List.mem_append]

omit [Fintype V] in
lemma drop_congr (p : G.Walk x y) (f g : V → ℝ) (heq : ∀ a ∈ vertices p, f a = g a)
    (e : Sym2 V) (he : e ∈ p.edges) : PathEnergy.dropSq f e = PathEnergy.dropSq g e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [PathEnergy.dropSq_mk, PathEnergy.dropSq_mk, heq u (p.fst_mem_support_of_mem_edges he),
      heq v (p.snd_mem_support_of_mem_edges he)]

/-- Every marked cut has a low-energy separator, also separating the earlier
vertices X from the part of the suffix beyond the cut. -/
def Cuts (N : Net V G.edgeSet) (S : Finset G.edgeSet) (K : ℝ)
    (X : Set V) (p : G.Walk x y) : Prop :=
  ∀ ⦃u v⦄ (l : G.Walk x u) (h : G.Adj u v) (r : G.Walk v y) (e : G.edgeSet),
    p = l.append (Walk.cons h r) → e.val = s(u,v) → e ∈ S →
    ∃ w : V → ℝ, (∀ a ∈ X ∪ vertices l, ∀ b ∈ vertices r, 1/4 ≤ w a - w b) ∧
      16 * traceCost N Sᶜ (fun a b => (w a - w b)^2) ≤ K

lemma Cuts.tail {N : Net V G.edgeSet} {S : Finset G.edgeSet} {K : ℝ} {X : Set V}
    {u v : V} {l : G.Walk x u} {h : G.Adj u v} {r : G.Walk v y}
    (hc : Cuts N S K X (l.append (Walk.cons h r))) :
    Cuts N S K (X ∪ vertices l) r := by
  intro i j a b c e hr he hs
  have hp : l.append (Walk.cons h r) =
      (l.append (Walk.cons h a)).append (Walk.cons b c) := by
    rw [← Walk.append_assoc, hr]
    rfl
  obtain ⟨w, hw, hw'⟩ := hc _ _ _ e hp he hs
  rw [vertices_cut, ← Set.union_assoc] at hw
  exact ⟨w, hw, hw'⟩

/-- Glue full-graph voltages of unmarked gaps with unit drops at the marks.
The costs are for the square of a pseudometric, so an extension to vertices
outside the path can be postponed until the entire path has been processed. -/
theorem gap_chain (N : Net V G.edgeSet) (S : Finset G.edgeSet) (K β : ℝ)
    (hK : 0 ≤ K) (hβ : 0 < β) (X : Set V) (p : G.Walk x y) (hp : p.IsPath)
    (hc : Cuts N S K X p)
    (hg : ∀ ⦃a b⦄ (q : G.Walk a b), q.IsSubwalk p → selected S q = ∅ →
      ∃ g : Gap N a b, (q.length : ℝ) ≤ lengthFactor β * g.drop) :
    ∃ d : Ramp N Sᶜ K X (vertices p) x y (selected S p).card,
      ((selected S p).card : ℝ) + ((p.length : ℝ) - (selected S p).card) / lengthFactor β ≤ d.T ∧
      ∀ e ∈ selected S p, PathEnergy.dropSq d.p e.val = 1 := by
  classical
  induction hn : p.length using Nat.strong_induction_on generalizing x X p with
  | ind n ih =>
    by_cases hs : (selected S p).Nonempty
    · obtain ⟨u, v, l, h, r, e, hp', he, hes, hl, hcard⟩ := first_mark S p hp hs
      subst p
      have hsub : r.IsSubwalk (l.append (Walk.cons h r)) :=
        (Walk.isSubwalk_cons r h).trans (Walk.isSubwalk_of_append_right rfl)
      have hlen : r.length < n := by simp [← hn, Walk.length_append]; omega
      obtain ⟨g, hgl⟩ := hg l (Walk.isSubwalk_of_append_left rfl) hl
      obtain ⟨d, hd, hmark⟩ := ih r.length hlen (X ∪ vertices l) r
        (Walk.isPath_of_isSubwalk hsub hp) hc.tail
        (fun {_ _} q hq => hg q (hq.trans hsub)) rfl
      obtain ⟨w, hw, hw'⟩ := hc l h r e rfl he hes
      have hdis : Disjoint (vertices l) (vertices r) :=
        Set.disjoint_left.mpr (List.disjoint_left.mp (by
          simpa using ((Walk.isPath_append _ _).mp hp).2.2 : l.support.Disjoint r.support))
      obtain ⟨t, ht, htl, htr⟩ := Ramp.join g d hK l.start_mem_support r.end_mem_support
        hdis w hw hw'
      have hcount : ((selected S (l.append (Walk.cons h r))).card : ℝ) =
          1 + ((selected S r).card : ℝ) := by exact_mod_cast hcard
      rw [vertices_cut, hcount, ← hn]
      refine ⟨t, ?_, ?_⟩
      · rw [ht]
        apply gap_factor hβ _ rfl g.drop hgl hd
        simp only [Walk.length_append, Walk.length_cons, Nat.cast_add, Nat.cast_one]
        ring
      · intro i hi
        have hmem := Finset.mem_filter.mp hi
        simp only [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons] at hmem
        rcases hmem.2 with hi' | hi' | hi'
        · have hi'' : i ∈ selected S l := Finset.mem_filter.mpr ⟨hmem.1, hi'⟩
          simp [hl] at hi''
        · rw [hi', PathEnergy.dropSq_mk, htl u l.end_mem_support, htr v r.start_mem_support,
            g.stop, d.start]
          ring
        · rw [drop_congr r _ _ htr i.val hi']
          exact hmark i (Finset.mem_filter.mpr ⟨hmem.1, hi'⟩)
    · have hnone := Finset.not_nonempty_iff_eq_empty.mp hs
      obtain ⟨g, hgl⟩ := hg p (Walk.isSubwalk_rfl p) hnone
      obtain ⟨d, hd, _⟩ := Ramp.base g Sᶜ X (vertices p) hK
      rw [hnone, Finset.card_empty, Nat.cast_zero, zero_add, sub_zero, ← hn]
      refine ⟨d, ?_, by simp⟩
      rw [hd]
      exact (div_le_iff₀ (by linarith [lengthFactor_ge hβ] : 0 < lengthFactor β)).mpr
        (by rwa [mul_comm])

end PathPrinting.GraphFlow
