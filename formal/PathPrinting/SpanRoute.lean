module

public import PathPrinting.SpanWalk

@[expose] public section
namespace PathPrinting.Hidden.Span
open Parity SimpleGraph

variable {r u n h : ℕ}

/-- The route joins the tail and the two heap legs, and detects the chosen
left leaf. -/
theorem joined (hr : 0 < r) (hu : 0 < u) (hh : 2*r = 2^h) (x : Pair r) :
    ∃ p : (graph (n := n) x).Walk (tip hu) (root hr true),
      p.IsPath ∧ p.length = u+h+1+h ∧
      ∀ i, hub false (Rail.leaf i) ∈ p.support ↔ i = x.1 := by
  obtain ⟨t,ht,lt,st⟩ := tail_path (n := n) x hu
  obtain ⟨l,hl,ll,sl⟩ := heap_path (u := u) (n := n) hr hh x false x.1
  obtain ⟨d,hd,ld,sd⟩ := heap_path (u := u) (n := n) hr hh x true x.2
  have a : (graph (u := u) (n := n) x).Adj (tail ⟨0,hu⟩) (root hr false) :=
    adj.mpr (Or.inr (Link.base hr hu))
  have c : (graph (u := u) (n := n) x).Adj (hub false (Rail.leaf x.1)) (hub true (Rail.leaf x.2)) :=
    adj.mpr (Or.inl Link.bridge)
  let p := (t.reverse.append (l.cons a)).append (d.reverse.cons c)
  have sp : p.support = t.support.reverse ++ l.support ++ d.support.reverse := by
    simp only [p,Walk.support_append,Walk.support_cons,List.tail_cons,Walk.support_reverse]
  refine ⟨p,Walk.IsPath.mk' ?_,?_,?_⟩
  · rw [sp,List.nodup_append,List.nodup_append]
    refine ⟨⟨by simpa using ht.reverse.support_nodup,hl.support_nodup,?_⟩,
      by simpa using hd.reverse.support_nodup,?_⟩
    · intro z hz y hy
      obtain ⟨i,rfl⟩ := st _ (List.mem_reverse.mp hz)
      obtain ⟨j,rfl,_⟩ := sl _ hy
      simp [hub,tail]
    · intro z hz y hy
      obtain ⟨i,rfl,_⟩ := sd _ (List.mem_reverse.mp hy)
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨j,rfl⟩ := st _ (List.mem_reverse.mp hz)
        simp [hub,tail]
      · obtain ⟨j,rfl,_⟩ := sl _ hz
        simp [hub]
  · simp only [p,Walk.length_append,Walk.length_cons,Walk.length_reverse,ll,lt,ld]
    omega
  · intro i
    rw [sp,List.mem_append,List.mem_append,List.mem_reverse,List.mem_reverse]
    constructor
    · rintro ((hi | hi) | hi)
      · obtain ⟨j,he⟩ := st _ hi
        simp [hub,tail] at he
      · obtain ⟨j,he,hj⟩ := sl _ hi
        have he' : Rail.leaf i = j := (Prod.mk.inj (Sum.inl.inj he)).2
        rcases hj with hj | hj
        · exact Rail.leaf_inj (he'.trans hj)
        · exact ((Rail.leaf_range i).not_gt (he'.symm ▸ hj)).elim
      · obtain ⟨j,he,_⟩ := sd _ hi
        simp [hub] at he
    · rintro rfl
      exact Or.inl (Or.inr l.end_mem_support)

end PathPrinting.Hidden.Span
