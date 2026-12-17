module

public import PathPrinting.Boundary
public import PathPrinting.Retained

@[expose] public section
noncomputable section

namespace PathPrinting.Forest

open SimpleGraph

variable {V : Type} [Fintype V] {G J : SimpleGraph V} {x y : V}

def zones (J : SimpleGraph V) (p : G.Walk x y) : Finset (Finset V) := by
  classical
  exact p.support.toFinset.image (zone J)

theorem zones_card (hG : G.IsAcyclic) (hJ : J ≤ G) (p : G.Walk x y)
    (hp : p.IsPath) :
    (zones J p).card = 1 + (p.edges.filter (outside J)).length := by
  classical
  induction p with
  | nil => simp [zones]
  | @cons a b c hab w ih =>
    have htail := Walk.isPath_of_isSubwalk (w.isSubwalk_cons hab) hp
    have hz : zones J (Walk.cons hab w) = insert (zone J a) (zones J w) := by
      simp [zones, Walk.support_cons]
    rw [hz]
    cases he : outside J s(a,b) with
    | false =>
      have heJ : J.Adj a b := (mem_edgeSet J).mp ((outside_false J _).mp he)
      have hin : zone J a ∈ zones J w := by
        rw [zone_congr heJ.reachable]
        exact Finset.mem_image.mpr ⟨b, by simp, rfl⟩
      rw [Finset.card_insert_of_mem hin, ih htail]
      simp [Walk.edges_cons, he]
    | true =>
      have hout : zone J a ∉ zones J w := by
        intro hin
        obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hin
        have hzs : z ∈ w.support := by simpa [zones] using hz
        have hreach : J.Reachable a z := by
          apply (mem_zone J a z).mp
          rw [← heq]
          exact (mem_zone J z z).mpr Reachable.rfl
        let q := Walk.cons hab (w.takeUntil z hzs)
        have hsub : q.IsSubwalk (Walk.cons hab w) := by
          refine ⟨.nil, w.dropUntil z hzs, ?_⟩
          simp [q, w.take_spec hzs]
        have hq : q.IsPath := Walk.isPath_of_isSubwalk hsub hp
        have hret : s(a,b) ∈ J.edgeSet :=
          retains_edge hG hJ q hq hreach (by simp [q])
        have hf := (outside_false J s(a,b)).mpr hret
        simp [he] at hf
      rw [Finset.card_insert_of_notMem hout, ih htail]
      simp [Walk.edges_cons, he]
      omega

end PathPrinting.Forest
