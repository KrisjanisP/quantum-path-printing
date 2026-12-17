module

public import PathPrinting.Bisect
public import PathPrinting.Regions

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph
variable {V : Type} {G K J D : SimpleGraph V} {x y z u v t : V}

/-- The edge filter used in a first-exit search. -/
def outside (J : SimpleGraph V) (e : Sym2 V) : Bool := by
  classical
  exact decide (e ∉ J.edgeSet)

@[simp] lemma outside_false (J : SimpleGraph V) (e : Sym2 V) :
    outside J e = false ↔ e ∈ J.edgeSet := by
  classical
  simp [outside]

lemma scan_lift (h : K ≤ G) (P : Sym2 V → Bool) (p : K.Walk x y) :
    scan P (p.mapLe h) = scan P p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change scan P (Walk.cons (h a) (p.mapLe h)) = _
    rw [scan,scan,ih]

theorem scan_inside (hG : G.IsAcyclic) (hJ : J ≤ G) (p : G.Walk x y) (hp : p.IsPath) :
    scan (outside J) p = none ↔ J.Reachable x y := by
  classical
  rw [scan_none]
  constructor
  · intro h
    induction p with
    | nil => exact Reachable.rfl
    | @cons a b c e q ih =>
      have he : J.Adj a b := (mem_edgeSet J).mp ((outside_false _ _).mp
        (h s(a,b) (by simp)))
      exact he.reachable.trans (ih (Walk.isPath_of_isSubwalk (q.isSubwalk_cons e) hp)
        (fun e he => h e (by simp [he])))
  · rintro ⟨q⟩
    have he : p = q.bypass.mapLe hJ :=
      Subtype.mk.inj (hG.subsingleton_path x y |>.elim ⟨p,hp⟩ ⟨_,q.bypass_isPath.mapLe _⟩)
    rw [he,Walk.edges_mapLe_eq_edges]
    exact fun e h => (outside_false _ _).mpr (q.bypass.edges_subset_edgeSet h)

/-- The near endpoint is in the current component and the target is
on the far side of the bridge in the original forest. -/
structure ExitAt (G J : SimpleGraph V) (x t u v : V) : Prop where
  near : J.Reachable x u
  out : ¬ J.Reachable x v
  edge : G.Adj u v
  beyond : (G.deleteEdges {s(u,v)}).Reachable v t

lemma ExitAt.catches (h : ExitAt G J x t u v) (hd : D ≤ J) :
    outside D s(u,v) = true := by
  by_contra! hno
  have he : D.Adj u v := (mem_edgeSet D).mp ((outside_false _ _).mp
    (Bool.eq_false_iff.mpr hno))
  exact h.out (h.near.trans (hd he).reachable)

lemma ExitAt.move (h : ExitAt G J x t u v) (hy : J.Reachable x y) : ExitAt G J y t u v :=
  ⟨hy.symm.trans h.near,fun hno => h.out (hy.trans hno),h.edge,h.beyond⟩

theorem exit_of_scan (hG : G.IsAcyclic) (hJ : J ≤ G) (p : G.Walk x t) (hp : p.IsPath)
    (hs : scan (outside J) p = some (u,v)) : ExitAt G J x t u v := by
  induction p with
  | nil => simp [scan] at hs
  | @cons a b c e q ih =>
    rw [scan] at hs
    split at hs
    · rename_i he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      refine ⟨Reachable.rfl,?_,e,?_⟩
      · intro hr
        have hno := (scan_inside hG hJ e.toWalk (by simp [e.ne])).mpr hr
        simp [scan,he] at hno
      · have hn := hp.isTrail.edges_nodup
        rw [Walk.edges_cons] at hn
        exact ⟨q.toDeleteEdges _ (by
          rintro w hw (rfl : w = s(a,b))
          exact (List.nodup_cons.mp hn).1 hw)⟩
    · rename_i he
      have hab : J.Adj a b := (mem_edgeSet J).mp ((outside_false _ _).mp
        (Bool.eq_false_iff.mpr he))
      exact (ih (Walk.isPath_of_isSubwalk (q.isSubwalk_cons e) hp) hs).move hab.reachable.symm

lemma ExitAt.split (h : ExitAt G J x t u v) (hG : G.IsAcyclic) (hJ : J ≤ G)
    (p : G.Walk x t) (hp : p.IsPath) :
    ∃ (l : G.Walk x u) (r : G.Walk v t), l.IsPath ∧ p = l.append (Walk.cons h.edge r) := by
  have hc : ∀ a, J.Reachable x a → ∀ b, J.Reachable x b →
      ∃ w : G.Walk a b, ∀ z ∈ w.support, J.Reachable x z := by
    intro a ha b hb
    obtain ⟨q⟩ := ha.symm.trans hb
    refine ⟨q.mapLe hJ,fun z hz => ha.trans (Walk.reachable_of_mem_support q.start_mem_support ?_)⟩
    simpa [Walk.support_mapLe_eq_support] using hz
  obtain ⟨l,r,hl,_,_,he⟩ := path_first_exit hG (D := {z | J.Reachable x z})
    h.near h.out Reachable.rfl h.edge hc h.beyond p hp
  exact ⟨l,r,hl,he⟩

theorem scan_exit (hG : G.IsAcyclic) (hJ : J ≤ G) (p : G.Walk x t) (hp : p.IsPath) :
    scan (outside J) p = some (u,v) ↔ ExitAt G J x t u v := by
  refine ⟨exit_of_scan hG hJ p hp,fun h => ?_⟩
  obtain ⟨l,r,hl,he⟩ := h.split hG hJ p hp
  rw [he,scan_append,(scan_inside hG hJ l hl).mpr h.near,Option.none_or,scan,
    ite_eq_left (h.catches le_rfl)]

/-- Searching toward a tag instead of the terminal gives exactly the
same oriented first marked edge for any predicate catching this exit.
This also permits a hit strictly before that exit. -/
theorem scan_toward (hG : G.IsAcyclic) (hJ : J ≤ G)
    (h : ExitAt G J x t u v) (hy : J.Reachable x y)
    (hz : (G.deleteEdges {s(u,v)}).Reachable v z)
    (P : Sym2 V → Bool) (hP : P s(u,v) = true)
    (a : G.Walk y z) (ha : a.IsPath) (b : G.Walk y t) (hb : b.IsPath) :
    scan P a = scan P b := by
  have h' := h.move hy
  have htag : ExitAt G J y z u v := ⟨h'.near,h'.out,h'.edge,hz⟩
  obtain ⟨l,r,hl,ea⟩ := htag.split hG hJ a ha
  obtain ⟨l',r',hl',eb⟩ := h'.split hG hJ b hb
  have heq : l = l' := Subtype.mk.inj (hG.subsingleton_path y u |>.elim ⟨l,hl⟩ ⟨l',hl'⟩)
  simp only [ea,eb,scan_append,scan,hP,ite_true,heq]

end PathPrinting.Forest
