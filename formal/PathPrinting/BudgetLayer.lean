module

public import PathPrinting.BudgetFront
public import PathPrinting.CutPartial

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten
open Locality SimpleGraph GraphFlow

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {s t x y : V}
  {p o : G.Walk s t} {w : D.Walk x y} {c : V → ℝ} {e : D.edgeSet}
  {β γ U η b N μ : ℝ} {X : Fin 10 → ℝ} {Y : Visit V → Fin 10 → ℝ}
  {R : Rules} {z : Prefix V}

/-- Apply the ten-clock contraction directly to the calls already
marked at any one depth of a required backup, including a paused one. -/
theorem required_contract (h : Room (Fintype.card V) N b U γ η)
    (hP : p.IsPath) (hb : 0 < β) (hp : DeletionCount p β)
    (hg : γ ≤ β/(32+33*β)) (ho : o.length = G.dist s t) (hc : ∀ v, 0 ≤ c v)
    (hd : D ≤ G) (hw : Witness w μ) (hw' : (w.mapLe hd).IsSubwalk o)
    (hm : 0 < μ) (hm' : μ ≤ 1) (hpos : 0 < w.length)
    (hbad : ¬ OnOptimum D x y e) (hf : NearEdge D x y (1/N^32) e)
    (hz : z.Valid η R (D.deleteEdges {e.val}) x y) (k : ℕ)
    (hx : Readings G c x y w.length U N b X)
    (hy : ∀ v ∈ z.layer k (D.deleteEdges {e.val}) x y,
      Readings G c v.src v.dst v.width U N b (Y v)) :
    let a := z.layer k (D.deleteEdges {e.val}) x y
    N^14 * (a.map (fun v => potential N (Y v))).sum ≤ potential N X := by
  obtain ⟨q,_,he,hlen,hq,_⟩ := backup_witness hw hpos hbad hf
  obtain ⟨ha,hh⟩ := hz.front hq hm hm' k
  have hn := zero_lt_one.trans_le h.size
  have hcost := (ha.heavy_length hh).trans (backup_reserve hw hpos hbad hf)
  rw [one_div,inv_mul_eq_div] at hcost
  have hlen' := (le_div_iff₀ (by positivity : 0 < N^32)).mp hcost
  have hmap : (q.mapLe ((D.deleteEdges_le _).trans hd)).IsSubwalk o := by
    rw [← he] at hw'
    have hcomp {F : SimpleGraph V} (hFD : F ≤ D) {u v : V} (l : F.Walk u v) :
        (l.mapLe hFD).mapLe hd = l.mapLe (hFD.trans hd) := by
      induction l with
      | nil => rfl
      | cons h t ih => simp [Walk.mapLe,ih]
    rwa [← hcomp]
  apply front_contract h hP hb hp hg ho hc _ hq.1 hmap (by omega) ha (hlen.symm ▸ hx) hy
  rw [hlen,mul_right_comm]
  exact hlen'

end PathPrinting.Electrical.Ten
