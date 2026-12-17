module

public import PathPrinting.TreePoint

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Electrical Balls Paid
variable {V : Type} {G D : SimpleGraph V} {key : Sym2 V → ℕ} {a b x y z u o t : V}
    {n d H M J L R : ℕ} {A : ℝ} {decode : ℕ → V × V}
    {c : V → ℕ} {P : Settings} {i : Fin (P.clocks+1)}

/-- Local consequence needed from an order, with distances measured
in the retained graph. The promise does not depend on the sampled pair. -/
def Routes (G : SimpleGraph V) (x y : V) (D : SimpleGraph V) (key : Sym2 V → ℕ)
    (J H n : ℕ) : Prop :=
  ∀ ⦃a b⦄, OnRoute G x y a → OnRoute G x y b → D.Reachable a b → D.dist a b ≤ J →
    ∃ p : (tree D key).Walk a b, p.IsPath ∧ p.length ≤ H ∧ Depth key n p

structure Limits (G D : SimpleGraph V) (x y : V) (key : Sym2 V → ℕ)
    (L J R H n : ℕ) : Prop where
  detour : ∀ z, Routes G x y (puncture D z) key J R n
  first : Routes G x y D key (L+R) H n
  large : R ≤ H

def fee (d n : ℕ) : ℕ := n*((d+1)+2*(3*(3*n)*(d+1))) + 3*(3*n)*(d+1)

/-- The two searches use different forests. Only their prefix
comparisons share a scale, clock and coding convention. -/
def advance [Fintype V] [DecidableEq V] (P : Settings) (c : V → ℕ)
    (H : ℕ) (i : Fin (P.clocks+1)) (D : SimpleGraph V) (key : Sym2 V → ℕ)
    (d : ℕ) (decode : ℕ → V × V) (n : ℕ) (x y z : V) : Paid V :=
  movePin (pivot d decode (query P c H i (puncture D z) key))
    (project (pivot d decode (query P c H i D key)) (3*n) x z) n x y z

variable [Fintype V] [DecidableEq V]

theorem advance_meets {q : (tree (puncture D z) key).Walk x y}
    (h : Tuned G o t c M P i A) (hd : D ≤ G) (hc : Fits D key d decode)
    (hh : 1 ≤ H) (hm : H ≤ M) (he : 5*P.θ < 1/24)
    (hz : OnRoute (tree D key) x y z) (hx : x ≠ z) (hne : x ≠ y)
    (hq : q.IsPath) (hl : q.length ≤ H) (hin : Inside G o M q) (hn : Depth key n q)
    (hf : ∀ u ∈ q.support, Frame D key (pivot d decode (query P c H i D key))
      ((d+1:ℝ)*A) ((d+1:ℝ)*P.η) (3*n) x z u) :
    Meets (advance P c H i D key d decode n x y z)
      (fun m => ∃ a b, Move G (tree D key) x y z m a b) (fee d n*A) (fee d n*P.η) := by
  have hp : puncture D z ≤ D := D.deleteEdges_le _
  have hor := tree_le (puncture D z) key
  have hq' := prepared h (hp.trans hd) (hc.sub hp) hh hm he hq hl hin hn
  have hnz : z ∉ q.support := by
    simpa only [Walk.support_mapLe_eq_support] using avoids_pin hx (q.mapLe hor)
  have ha := h.nonneg
  have hη := h.precision.risk
  have hproj := fun u hu => project_meets hc.inj (by positivity) (by positivity) (hf u hu)
  have hr := movePin_meets (forest hc.inj) (hor.trans (hp.trans hd)) hz hx hne hnz
    (by positivity) (by positivity) (by positivity) (by positivity) hq' hproj
  apply hr.weaken (fun _ h => h)
  all_goals unfold fee; push_cast; exact le_of_eq (by ring)

end PathPrinting.Blocks.Kruskal
