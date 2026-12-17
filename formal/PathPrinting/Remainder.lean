module

public import PathPrinting.Machine
public import PathPrinting.Divide

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph
variable {V : Type} {G J : SimpleGraph V} {Q : CutPlan G}
  {σ : Q.Seeds} {x y u v a b : V} {i : ℕ}

/-- Every child meeting this remaining suffix lies wholly in the suffix
as far as the original route is concerned. -/
def Whole (Q : CutPlan G) (J : SimpleGraph V) (w : G.Walk a b) : Prop :=
  ∀ z ∈ w.support, ∀ t ∈ Q.route.support, J.Reachable z t → t ∈ w.support

theorem Interval.whole {p : G.Walk x y} (hp : Q.Interval σ i p) :
    Q.Whole (Q.graph σ x (i+1)) p := by
  intro z hz t ht hzt
  exact (hp.support _).mpr ⟨ht,((hp.support z).mp hz).2.trans (hzt.mono (Q.graph_step σ x i))⟩

theorem Whole.cut {l : G.Walk a u} {r : G.Walk v b} {e : G.Adj u v}
    (h : Q.Whole J (l.append (Walk.cons e r)))
    (hsep : ∀ z ∈ l.support, ∀ t ∈ r.support, ¬ J.Reachable z t) :
    Q.Whole J l ∧ Q.Whole J r := by
  simp only [Whole,split_support,List.mem_append] at h
  constructor
  · intro z hz t ht hzt
    exact (h z (.inl hz) t ht hzt).resolve_right (fun hs => hsep z hz t hs hzt)
  · intro z hz t ht hzt
    exact (h z (.inr hz) t ht hzt).resolve_left (fun hs => hsep t hs z hz hzt.symm)

theorem Whole.interval {w : G.Walk a b} (h : Q.Whole (Q.graph σ a i) w)
    (hQ : Q.Valid) (hw : w.IsSubwalk Q.route) (hab : (Q.graph σ a i).Reachable a b) :
    Q.Interval σ i w := by
  classical
  refine ⟨hw,fun z => ⟨fun hz => ⟨hw.support_subset hz,?_⟩,
    fun ht => h a w.start_mem_support z ht.1 ht.2⟩⟩
  obtain ⟨q⟩ := hab
  have hle : Q.graph σ a i ≤ G := G.deleteEdges_le _
  have he : w = q.bypass.mapLe hle := Subtype.mk.inj
    (hQ.forest.subsingleton_path a b |>.elim
      ⟨w,Walk.isPath_of_isSubwalk hw hQ.path⟩ ⟨_,q.bypass_isPath.mapLe _⟩)
  rw [he,Walk.support_mapLe_eq_support] at hz
  exact Walk.reachable_of_mem_support q.bypass.start_mem_support hz

theorem Interval.subgraph {p : G.Walk x y} (h : Q.Interval σ i p)
    (ha : a ∈ p.support) :
    Q.graph σ x (i+1) = Q.graph σ a (i+1) ∧
      Q.stamps σ x (i+1) = Q.stamps σ a (i+1) := by
  have hxa := ((h.support a).mp ha).2
  exact ⟨Q.sibling_graph σ i hxa,Q.sibling_stamps σ i hxa⟩

theorem Interval.child {p : G.Walk x y} (h : Q.Interval σ i p)
    (hQ : Q.Valid) {w : G.Walk a b} (hw : w.IsSubwalk p)
    (hall : Q.Whole (Q.graph σ x (i+1)) w)
    (hab : (Q.graph σ x (i+1)).Reachable a b) : Q.Interval σ (i+1) w := by
  rw [(h.subgraph (hw.support_subset w.start_mem_support)).1] at hall hab
  exact hall.interval hQ (hw.trans h.sub) hab

lemma no_cuts {w : G.Walk a b} :
    (w.edges.filter (outside J)).length = 0 ↔ scan (outside J) w = none := by
  simp [List.filter_eq_nil_iff,scan_none]

end PathPrinting.Forest.CutPlan
