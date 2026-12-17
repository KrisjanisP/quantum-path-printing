module

public import PathPrinting.InspectPublic

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open SimpleGraph Kruskal

def points {V : Type} [DecidableEq V] (a b : V) (es : List (Sym2 V)) : Finset V :=
  insert a (insert b (es.toFinset.biUnion fun e => e.toFinset))

def sub {V : Type} (G : SimpleGraph V) (es : List (Sym2 V)) :=
  G.deleteEdges {f | f ∈ es}

theorem points_card {V : Type} [DecidableEq V] (a b : V) (es : List (Sym2 V)) :
    (points a b es).card ≤ 2 + 2 * es.length := by
  have h := Finset.card_biUnion_le_card_mul es.toFinset Sym2.toFinset 2 (by
    intro e _
    rw [Sym2.card_toFinset]
    split <;> decide)
  have hl := es.toFinset_card_le
  change (insert a (insert b (es.toFinset.biUnion Sym2.toFinset))).card ≤ _
  have ha := Finset.card_insert_le a (insert b (es.toFinset.biUnion Sym2.toFinset))
  have hb := Finset.card_insert_le b (es.toFinset.biUnion Sym2.toFinset)
  omega

theorem mem_points {V : Type} [DecidableEq V] {a b x : V} {es : List (Sym2 V)} :
    x ∈ points a b es ↔ x = a ∨ x = b ∨ ∃ e ∈ es, x ∈ e := by
  simp only [points, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset, Sym2.mem_toFinset]

/-- Either the whole walk avoids the list or its last listed edge precedes a clean suffix. -/
private theorem split_last {V : Type} {G : SimpleGraph V} {es : List (Sym2 V)}
    {a v : V} (p : G.Walk a v) :
    (∀ e ∈ p.edges, e ∉ es) ∨
      ∃ (x y : V) (r : G.Walk a x) (h : G.Adj x y) (q : G.Walk y v),
        p = (r.concat h).append q ∧ s(x,y) ∈ es ∧ (∀ e ∈ q.edges, e ∉ es) := by
  induction p with
  | nil => exact Or.inl (by simp)
  | @cons u w _ h p ih =>
    rcases ih with hp | ⟨x, y, r, k, q, heq, hk, hq⟩
    · by_cases hh : s(u,w) ∈ es
      · exact Or.inr ⟨u, w, .nil, h, p, rfl, hh, hp⟩
      · refine Or.inl ?_
        intro e he
        rw [Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he
        · exact hh
        · exact hp e he
    · refine Or.inr ⟨x, y, r.cons h, k, q, ?_, hk, hq⟩
      simpa only [Walk.concat_cons, Walk.cons_append] using congrArg (Walk.cons h) heq

/-- A shorter portal and one available leg suffice, even when the
target v is not itself a portal. -/
theorem last_leg {V : Type} [DecidableEq V] {G : SimpleGraph V} {a b v : V}
    {es : List (Sym2 V)} (hn : v ≠ a) (hr : G.Reachable a v) :
    ∃ u ∈ points a b es, G.Reachable a u ∧ G.dist a u < G.dist a v ∧
      ((s(u,v) ∈ es ∧ G.dist a v = G.dist a u + 1) ∨
        ∃ q : (sub G es).Walk u v, G.dist a v = G.dist a u + q.length) := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  rcases split_last (es := es) p with hs | ⟨x, y, r, h, q, heq, he, hs⟩
  · have hpos : 0 < G.dist a v :=
      Nat.pos_of_ne_zero (fun hz => hn ((hr.dist_eq_zero_iff.mp hz).symm))
    let p' : (sub G es).Walk a v := p.toDeleteEdges {f | f ∈ es} hs
    have hp' : p'.length = p.length := Walk.length_transfer p _
    refine ⟨a, mem_points.mpr (.inl rfl), Reachable.refl a, ?_, .inr ⟨p', ?_⟩⟩
    · simpa only [SimpleGraph.dist_self] using hpos
    · simp only [SimpleGraph.dist_self, Nat.zero_add, hp', hp]
  · have hpref := length_eq_dist_of_subwalk hp (Walk.isSubwalk_of_append_left heq)
    have hlen : G.dist a v = G.dist a y + q.length := by
      rw [← hp, heq, Walk.length_append, hpref]
    by_cases hz : q.length = 0
    · have hxy : y = v := Walk.eq_of_length_eq_zero hz
      have hlen' : G.dist a v = G.dist a x + 1 := by
        have hsplit : p = r.append (q.cons h) := heq.trans (Walk.concat_append r h q)
        have hr' := length_eq_dist_of_subwalk hp (Walk.isSubwalk_of_append_left hsplit)
        rw [← hp, heq, Walk.length_append, Walk.length_concat, hr', hz, Nat.add_zero]
      refine ⟨x, mem_points.mpr (.inr (.inr ⟨s(x,y), he, Sym2.mem_mk_left x y⟩)),
        r.reachable, by omega, .inl ⟨hxy ▸ he, hlen'⟩⟩
    · let q' : (sub G es).Walk y v := q.toDeleteEdges {f | f ∈ es} hs
      have hq' : q'.length = q.length := Walk.length_transfer q _
      exact ⟨y, mem_points.mpr (.inr (.inr ⟨s(x,y), he, Sym2.mem_mk_right x y⟩)),
        (r.concat h).reachable, by omega, .inr ⟨q', by rwa [hq']⟩⟩

end PathPrinting.Blocks.Portal
