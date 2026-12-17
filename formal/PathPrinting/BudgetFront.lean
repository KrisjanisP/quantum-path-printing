module

public import PathPrinting.BudgetTen
public import PathPrinting.CutConserve

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Locality SimpleGraph GraphFlow

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {s t x y : V}
  {p o : G.Walk s t} {w : D.Walk x y} {i d : ℕ} {a : List (Visit V)}

omit [Fintype V] in
theorem Placed.pins {J : List (Span o.length)} (h : Placed o.getVert i d a J)
    (hx : o.getVert i = x) (I : Span o.length) (hi : I ∈ J.toFinset) :
    ClockReuse.Ball G x (o.getVert I.left) d ∧ ClockReuse.Ball G x (o.getVert I.right) d := by
  obtain ⟨hl,hr⟩ := h.inside I (List.mem_toFinset.mp hi)
  have hv : ∀ k, i ≤ k → k ≤ i+d → k ≤ o.length → ClockReuse.Ball G x (o.getVert k) d := by
    intro k hk hk' hlen
    obtain ⟨v,_,he⟩ := segment_exists o hk hlen
    rw [← hx]
    apply Balls.clockBall_iff.mpr
    exact ⟨v.reachable,Nat.cast_le.mpr ((G.dist_le v).trans (by omega))⟩
  exact ⟨hv _ hl (I.lt.le.trans hr) (I.lt.le.trans I.bound),hv _ (hl.trans I.lt.le) hr I.bound⟩

namespace Ten
variable {c : V → ℝ} {β γ U η b N : ℝ} {X : Fin 10 → ℝ} {Y : Visit V → Fin 10 → ℝ}

/-- Measured budgets on any selected frontier. The ambient optimum
used to pack the charges is reconstructed here, not fixed in advance. -/
theorem front_contract (h : Room (Fintype.card V) N b U γ η)
    (hP : p.IsPath) (hb : 0 < β) (hp : DeletionCount p β)
    (hg : γ ≤ β/(32+33*β)) (ho : o.length = G.dist s t) (hc : ∀ v, 0 ≤ c v)
    (hd : D ≤ G) (hw : w.length = D.dist x y) (hw' : (w.mapLe hd).IsSubwalk o)
    (hpos : 0 < w.length) (ha : Front D x y a)
    (hx : Readings G c x y w.length U N b X)
    (hy : ∀ z ∈ a, Readings G c z.src z.dst z.width U N b (Y z))
    (hl : η*N^32*(a.map Visit.width).sum ≤ w.length) :
    N^14 * (a.map (fun z => potential N (Y z))).sum ≤ potential N X := by
  obtain ⟨q,l,r,_,_,hu,J,hJ⟩ := ha.ambient hd hw ho hw'
  let u := (l.append (q.mapLe hd)).append r
  have he : u.getVert l.length = x := by
    rw [show u = (l.append (q.mapLe hd)).append r from rfl,Walk.getVert_append',
      Walk.getVert_append']
    simp
  obtain ⟨g,hg',heq⟩ := hJ.transfer Y
  have hm : ∀ I ∈ J.toFinset, Readings G c (u.getVert I.left) (u.getVert I.right)
      I.len U N b (g I) := by
    intro I hI
    obtain ⟨z,hz,⟨hs,ht,he'⟩,hval⟩ := hg' I hI
    rw [hval,he']
    exact (show u.getVert I.left = z.src from hs).symm ▸
      (show u.getVert I.right = z.dst from ht).symm ▸ hy z hz
  have hl' : η*N^32*(∑ I ∈ J.toFinset, (I.len:ℝ)) ≤ w.length := by
    rw [← Nat.cast_sum,hJ.width]
    exact hl
  have hsum := contract h hP hb hp hg hu hc hJ.separate hpos hx hm (hJ.pins he) hl'
  rw [List.sum_toFinset _ hJ.nodup] at hsum
  have hmap := congrArg (List.map (potential N)) heq
  simp only [List.map_map,Function.comp_def] at hmap
  rw [hmap] at hsum
  exact hsum

end Ten
end PathPrinting.Electrical
