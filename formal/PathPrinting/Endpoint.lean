module

public import PathPrinting.Boundary
public import PathPrinting.Retained

@[expose] public section
noncomputable section

namespace PathPrinting.Forest

open SimpleGraph

variable {V : Type} {G J : SimpleGraph V} {s t x y : V}

def lastOf (t : V) (o : Option (V × V)) := (o.map Prod.fst).getD t

theorem endpoint (hG : G.IsAcyclic) (hJ : J ≤ G) (p : G.Walk s t)
    (hp : p.IsPath) (w : G.Walk x y) (hw : w.IsSubwalk p)
    (hs : ∀ z, z ∈ w.support ↔ z ∈ p.support ∧ J.Reachable x z) :
    ∀ a ∈ w.support, ∀ q : G.Walk a t, q.IsPath →
      lastOf t (scan (outside J) q) = y := by
  classical
  obtain ⟨pre, post, hsplit⟩ := hw
  have hwp : (w.append post).IsPath := by
    apply Walk.isPath_of_isSubwalk _ hp
    exact ⟨pre, .nil, by simpa [Walk.append_assoc] using hsplit⟩
  intro a ha q hq
  let tail := w.dropUntil a ha
  have htail : tail.IsPath :=
    Walk.isPath_of_isSubwalk ((w.isSubwalk_dropUntil ha).trans
      (Walk.isSubwalk_of_append_left rfl)) hwp
  have hfull : (tail.append post).IsPath := by
    apply Walk.isPath_of_isSubwalk _ hwp
    refine ⟨w.takeUntil a ha, .nil, ?_⟩
    simp only [Walk.append_nil, tail, Walk.append_assoc, Walk.take_spec]
  have heq : q = tail.append post :=
    Subtype.mk.inj (hG.subsingleton_path a t |>.elim ⟨q, hq⟩ ⟨_, hfull⟩)
  have hscan : scan (outside J) tail = none := by
    apply (scan_inside hG hJ tail htail).mpr
    exact (hs a).mp ha |>.2.symm.trans ((hs y).mp w.end_mem_support |>.2)
  rw [heq, scan_append, hscan]
  cases post with
  | nil => simp [scan, lastOf]
  | @cons _ z _ edge rest =>
    have hz : z ∉ w.support := by
      intro hz
      have hn := hwp.support_nodup
      rw [Walk.support_append, List.nodup_append] at hn
      exact hn.2.2 z hz z (by simp) rfl
    have hout : outside J s(y,z) = true := by
      cases hb : outside J s(y,z) with
      | true => rfl
      | false =>
        have he : J.Adj y z := (mem_edgeSet J).mp ((outside_false J _).mp hb)
        have hz' : z ∈ p.support := by
          rw [hsplit]
          exact Walk.support_subset_support_append_right _ _ (by simp)
        exact False.elim (hz ((hs z).mpr ⟨hz', ((hs y).mp w.end_mem_support).2.trans he.reachable⟩))
    simp [scan, hout, lastOf]

end PathPrinting.Forest
