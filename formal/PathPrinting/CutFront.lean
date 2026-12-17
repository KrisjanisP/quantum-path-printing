module

public import PathPrinting.CutCost

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow

structure Visit (V : Type) where
  graph : SimpleGraph V
  src : V
  dst : V

variable {V : Type} [Fintype V] {D : SimpleGraph V} {x y u v : V}
  {p : D.Walk x y} {R : Rules} {μ η ζ : ℝ} {a b d : List (Visit V)}

def Visit.width (t : Visit V) := t.graph.dist t.src t.dst
def Visit.loss (t : Visit V) := reserve t.graph t.src t.dst
def Visit.heavy (η : ℝ) (t : Visit V) := η*t.width ≤ t.loss

/-- Select any antichain of positive-length calls, in left-to-right
order. A started call may be selected before its own split. A skipped
subtree need not have run at all. The constructor allows any further
deletions that preserve the total distance. -/
inductive Front : SimpleGraph V → V → V → List (Visit V) → Prop
  | skip {D : SimpleGraph V} {x y : V} (hr : D.Reachable x y) : Front D x y []
  | take {D : SimpleGraph V} {x y : V} (hl : 0 < D.dist x y) : Front D x y [⟨D,x,y⟩]
  | fork {L H D : SimpleGraph V} {x u v y : V} {a b : List (Visit V)}
      (hl : L ≤ D) (hr : H ≤ D) (adj : D.Adj u v)
      (ht : L.dist x u + 1 + H.dist v y = D.dist x y)
      (left : Front L x u a) (right : Front H v y b) : Front D x y (a++b)

omit [Fintype V] in
theorem Front.reachable (h : Front D x y d) : D.Reachable x y := by
  cases h with
  | skip hr => exact hr
  | take hl => exact (dist_ne_zero_iff_ne_and_reachable.mp hl.ne').2
  | fork _ _ _ ht _ _ =>
    exact (dist_ne_zero_iff_ne_and_reachable.mp (by omega : D.dist x y ≠ 0)).2

theorem Front.split (hs : Split D x y R (u,v)) (hp : Witness p μ)
    (hm : 0 < μ) (hm' : μ ≤ 1) (ha : Front (D.deleteEdges {s(u,v)}) x u a)
    (hb : Front (D.deleteEdges {s(u,v)}) v y b) : Front D x y (a++b) := by
  obtain ⟨q,hq,i,hstep,_⟩ := hs
  have adj : D.Adj u v := by
    simpa only [hstep.2.1,hstep.2.2] using q.adj_getVert_succ hstep.1
  obtain ⟨l,r,hl,hr,ht,_⟩ := change_split p q hp hm hm' hq adj (hstep.forward adj)
  exact .fork (D.deleteEdges_le _) (D.deleteEdges_le _) adj
    (by rw [← hl.1,← hr.1,ht,hp.1]) ha hb

theorem Front.loss (h : Front D x y d) :
    (d.map Visit.loss).sum ≤ reserve D x y := by
  induction h with
  | skip hr => exact reserve_nonneg hr
  | take => simp [Visit.loss]
  | fork hl hr adj ht left right ihl ihr =>
    rw [List.map_append,List.sum_append]
    exact (add_le_add ihl ihr).trans
      (reserve_split hl hr left.reachable right.reachable adj ht)

theorem Front.heavy_length (h : Front D x y d) (hh : ∀ t ∈ d, Visit.heavy η t) :
    η*(d.map Visit.width).sum ≤ reserve D x y := by
  apply le_trans _ h.loss
  clear h
  induction d with
  | nil => simp
  | cons t d ih =>
    rw [List.map_cons,List.sum_cons,Nat.cast_add,mul_add,List.map_cons,List.sum_cons]
    exact add_le_add (hh t (by simp)) (ih fun u hu => hh u (by simp [hu]))

theorem backup_front {e : D.edgeSet} (hp : Witness p μ) (hl : 0 < p.length)
    (hbad : ¬ OnOptimum D x y e) (hf : NearEdge D x y ζ e)
    (hη : 0 < η) (hz : ζ < η) (h : Front (D.deleteEdges {e.val}) x y d)
    (hh : ∀ t ∈ d, Visit.heavy η t) :
    ((d.map Visit.width).sum:ℝ) ≤ ζ/η*p.length ∧ (d.map Visit.width).sum < p.length := by
  have hcost := (h.heavy_length hh).trans (backup_reserve hp hl hbad hf)
  have hlen : (0:ℝ) < p.length := by exact_mod_cast hl
  constructor
  · rw [div_mul_eq_mul_div,le_div_iff₀ hη,mul_comm]
    exact hcost
  · have := lt_of_le_of_lt hcost (mul_lt_mul_of_pos_right hz hlen)
    exact_mod_cast (lt_of_mul_lt_mul_left this hη.le)

end PathPrinting.Electrical
