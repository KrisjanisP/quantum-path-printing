module

public import PathPrinting.MarkedPath

@[expose] public section

noncomputable section

namespace PathPrinting.GraphFlow

open SimpleGraph
open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V} {x y : V}

attribute [local instance] Classical.propDecidable

def selected (S : Finset G.edgeSet) (p : G.Walk x y) : Finset G.edgeSet :=
  S.filter fun e => e.val ∈ p.edges

theorem selected_append (S : Finset G.edgeSet) {z : V} (p : G.Walk x y)
    (q : G.Walk y z) : selected S (p.append q) = selected S p ∪ selected S q := by
  classical
  ext e
  simp [selected, Walk.edges_append, and_or_left]

theorem selected_cons (S : Finset G.edgeSet) {z : V} (h : G.Adj x y)
    (p : G.Walk y z) : selected S (Walk.cons h p) =
      if (⟨s(x,y), h⟩ : G.edgeSet) ∈ S then insert ⟨s(x,y), h⟩ (selected S p)
      else selected S p := by
  classical
  ext e
  by_cases hs : (⟨s(x,y), h⟩ : G.edgeSet) ∈ S
  · simp only [ite_eq_left hs, selected, Walk.edges_cons, List.mem_cons, Finset.mem_filter, Finset.mem_insert]
    have he : e.val = s(x,y) → e ∈ S := by
      intro eq
      have : e = ⟨s(x,y), h⟩ := Subtype.ext eq
      simpa [this] using hs
    simp only [Subtype.ext_iff, and_or_left]
    aesop
  · simp only [ite_eq_right hs, selected, Walk.edges_cons, List.mem_cons, Finset.mem_filter]
    have he : e ∈ S → e.val ≠ s(x,y) := by
      intro hem eq
      apply hs
      have : e = ⟨s(x,y), h⟩ := Subtype.ext eq
      simpa [this] using hem
    simp only [and_or_left]
    aesop

theorem split_edge (p : G.Walk x y) (e : G.edgeSet) (he : e.val ∈ p.edges) :
    ∃ u v, ∃ l : G.Walk x u, ∃ h : G.Adj u v, ∃ r : G.Walk v y,
      p = l.append (Walk.cons h r) ∧ e.val = s(u,v) := by
  induction p with
  | nil => simp at he
  | @cons a b c h p ih =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · exact ⟨a, b, .nil, h, p, rfl, he⟩
    · obtain ⟨u, v, l, hh, r, hp, he⟩ := ih he
      exact ⟨u, v, .cons h l, hh, r, by simp [hp], he⟩

theorem first_mark (S : Finset G.edgeSet) (p : G.Walk x y) (hp : p.IsPath)
    (hs : (selected S p).Nonempty) :
    ∃ u v, ∃ l : G.Walk x u, ∃ h : G.Adj u v, ∃ r : G.Walk v y,
      ∃ e : G.edgeSet, p = l.append (Walk.cons h r) ∧ e.val = s(u,v) ∧
        e ∈ S ∧ selected S l = ∅ ∧ (selected S p).card = 1 + (selected S r).card := by
  classical
  induction p with
  | nil => simp [selected] at hs
  | @cons a b c h p ih =>
    let e : G.edgeSet := ⟨s(a,b), h⟩
    by_cases he : e ∈ S
    · have hnot : e ∉ selected S p := by
        intro hm
        have ht := ((Walk.isTrail_cons h p).mp hp.isTrail).2
        exact ht (Finset.mem_filter.mp hm).2
      refine ⟨a, b, .nil, h, p, e, rfl, rfl, he, by simp [selected], ?_⟩
      rw [selected_cons, ite_eq_left he, Finset.card_insert_of_notMem hnot]
      omega
    · have hs' : (selected S p).Nonempty := by simpa [selected_cons, he, e] using hs
      obtain ⟨u, v, l, hh, r, f, hp', hf, hfs, hl, hc⟩ := ih hp.of_cons hs'
      refine ⟨u, v, .cons h l, hh, r, f, ?_, hf, hfs, ?_, ?_⟩
      · simp [hp']
      · simpa [selected_cons, he, e] using hl
      · simpa [selected_cons, he, e] using hc

theorem selected_energy [Fintype V] (S : Finset G.edgeSet) (N : Flow.Net V G.edgeSet)
    (hN : IsOrientation G N) (p : G.Walk x y) (w : V → ℝ)
    (hm : ∀ ⦃u v⦄ (l : G.Walk x u) (h : G.Adj u v) (r : G.Walk v y),
      p = l.append (Walk.cons h r) → (⟨s(u,v),h⟩ : G.edgeSet) ∈ S → w u - w v = 1) :
    ∑ e ∈ selected S p, (Flow.grad N w e)^2 = ((selected S p).card : ℝ) := by
  classical
  calc
    ∑ e ∈ selected S p, (Flow.grad N w e)^2 = ∑ _e ∈ selected S p, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro e he
      obtain ⟨u, v, l, h, r, hsplit, hedge⟩ := split_edge p e (Finset.mem_filter.mp he).2
      have hes : (⟨s(u,v),h⟩ : G.edgeSet) ∈ S := by
        have : e = ⟨s(u,v),h⟩ := Subtype.ext hedge
        simpa [← this] using (Finset.mem_filter.mp he).1
      have hw := hm l h r hsplit hes
      have hd : (Flow.grad N w e)^2 = PathEnergy.dropSq w e.val := by
        simp only [Flow.grad, ← hN e, PathEnergy.dropSq_mk]
      rw [hd, hedge, PathEnergy.dropSq_mk, hw]
      norm_num
    _ = _ := by simp

end PathPrinting.GraphFlow
