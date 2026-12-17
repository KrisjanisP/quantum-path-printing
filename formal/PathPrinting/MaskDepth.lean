module

public import PathPrinting.KruskalDescent

@[expose] public section
namespace PathPrinting.Blocks.Thin
open SimpleGraph Kruskal

/-- Strict pivot comparisons exclude the pivot from both children.
Count the distinct edges in one batch at a time. -/
theorem batch_depth {V : Type} [DecidableEq V] {T : SimpleGraph V} {x y : V}
    {p : T.Walk x y} {key : Sym2 V → ℕ} {l B : ℕ} {cut : ℕ → ℕ}
    (hz : cut 0 = 0)
    (hl : ∀ e ∈ p.edges, key e < cut l)
    (hc : ∀ j < l, ∀ ⦃a b⦄ (q : T.Walk a b), q.IsSubwalk p →
      (∀ e ∈ q.edges, key e < cut (j+1)) →
      (q.edges.toFinset.filter (fun e => cut j ≤ key e)).card ≤ B) :
    Depth key (l*B) p := by
  suffices hall : ∀ ⦃a b⦄ (q : T.Walk a b), q.IsSubwalk p →
      (∀ e ∈ q.edges, key e < cut l) → Depth key (l*B) q by
    exact hall p p.isSubwalk_rfl hl
  clear hl
  revert hc
  induction l with
  | zero =>
    intro _ a b q _ hq
    rw [Nat.zero_mul]
    change q.Nil
    refine Walk.edges_eq_nil.mp (List.eq_nil_iff_forall_not_mem.mpr ?_)
    intro e he
    exact Nat.not_lt_zero _ (by simpa only [hz] using hq e he)
  | succ l ih =>
    intro hc
    have lift (k : ℕ) : ∀ ⦃a b⦄ (q : T.Walk a b), q.IsSubwalk p →
        (∀ e ∈ q.edges, key e < cut (l+1)) →
        (q.edges.toFinset.filter (fun e => cut l ≤ key e)).card ≤ k →
        Depth key (l*B+k) q := by
      induction k with
      | zero =>
        intro a b q hqp _ hk
        rw [Nat.add_zero]
        refine ih (fun j hj => hc j (Nat.lt_succ_of_lt hj)) q hqp ?_
        intro e he
        by_contra! hge
        have hem : e ∈ q.edges.toFinset.filter (fun e => cut l ≤ key e) :=
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he,hge⟩
        have hpos := Finset.card_pos.mpr ⟨e,hem⟩
        omega
      | succ k ihk =>
        intro a b q hqp hq hk
        change Depth key (Nat.succ (l*B+k)) q
        intro u v left h right he hleft hright
        have hleft' : left.IsSubwalk q := ⟨.nil, right.cons h, by simpa using he⟩
        have hright' : right.IsSubwalk q :=
          ⟨left.concat h, .nil, by simpa [Walk.concat_append] using he⟩
        have hmem : s(u,v) ∈ q.edges := by simp [he, Walk.edges_append]
        have descend {c d : V} (w : T.Walk c d) (hw : w.IsSubwalk q)
            (hsmall : ∀ e ∈ w.edges, key e < key s(u,v)) : Depth key (l*B+k) w := by
          refine ihk w (hw.trans hqp) (fun e ew => hq e (hw.edges_subset ew)) ?_
          by_cases hband : cut l ≤ key s(u,v)
          · have hpivot : s(u,v) ∈ q.edges.toFinset.filter (fun e => cut l ≤ key e) :=
              Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hmem,hband⟩
            have hsub : w.edges.toFinset.filter (fun e => cut l ≤ key e) ⊆
                (q.edges.toFinset.filter (fun e => cut l ≤ key e)).erase s(u,v) := by
              intro e em
              obtain ⟨em, eb⟩ := Finset.mem_filter.mp em
              have ew := List.mem_toFinset.mp em
              refine Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr
                ⟨List.mem_toFinset.mpr (hw.edges_subset ew),eb⟩⟩
              rintro rfl
              exact (lt_irrefl _) (hsmall _ ew)
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hpivot] at hcard
            omega
          · have hEmpty : w.edges.toFinset.filter (fun e => cut l ≤ key e) = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro e em
              obtain ⟨em,eb⟩ := Finset.mem_filter.mp em
              exact hband (le_trans eb (hsmall e (List.mem_toFinset.mp em)).le)
            simp [hEmpty]
        exact ⟨descend left hleft' hleft,descend right hright' hright⟩
    intro a b q hqp hq
    rw [Nat.succ_mul]
    exact lift B q hqp hq (hc l (Nat.lt_succ_self l) q hqp hq)

end PathPrinting.Blocks.Thin
