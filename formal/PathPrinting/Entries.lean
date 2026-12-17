module

public import PathPrinting.ChildCount
public import PathPrinting.SkipGraph
public import PathPrinting.Inheritance
public import PathPrinting.Forest

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Finset Recovery
variable {V I : Type} {G : SimpleGraph V} {Q : CutPlan G} {σ : Q.Seeds}

/-- The entered components of a possibly interrupted traversal. Pins and
indices are proof data. No order, fanout or cost is built into this type. -/
structure Entries (Q : CutPlan G) (σ : Q.Seeds) (I : Type) where
  level : I → Fin (Q.m+1)
  pin : I → V
  route : ∀ i, pin i ∈ Q.route.support
  unique : ∀ i j, level i = level j →
    (Q.graph σ (pin i) (level i)).Reachable (pin i) (pin j) → i = j

theorem sibling_graph (Q : CutPlan G) (σ : Q.Seeds) {x y : V} (k : ℕ)
    (h : (Q.graph σ x k).Reachable x y) :
    Q.graph σ x (k+1) = Q.graph σ y (k+1) := by
  simp only [graph,state,← Q.state_eq σ k h,update,Q.visible_congr _ h]

namespace Entries

variable (E : Q.Entries σ I)

def net (i : I) := Q.graph σ (E.pin i) (E.level i)

def Below (i v : I) : Prop :=
  E.level v < E.level i ∧ (E.net v).Reachable (E.pin v) (E.pin i)

/-- A strict pointer is inherited even when the immediate parent is
itself uncoded. At a parentless node the pointer must be absent. -/
structure Links (par p : I → Option I) (coded : I → Bool) : Prop where
  step : ∀ i v, par i = some v → (E.level i).val = (E.level v).val + 1 ∧
    (E.net v).Reachable (E.pin v) (E.pin i)
  inheritPtr : Inherits par p coded

variable {E} {i j v : I} {par p : I → Option I} {coded : I → Bool}

lemma nested (h : E.Below i v) : E.net i ≤ E.net v := by
  unfold net
  rw [Q.graph_eq σ _ h.2]
  exact Q.graph_anti σ _ (Fin.le_iff_val_le_val.mp h.1.le)

lemma below_trans (h : E.Below i j) (g : E.Below j v) : E.Below i v :=
  ⟨g.1.trans h.1,g.2.trans (h.2.mono (nested g))⟩

theorem Links.ancestor (h : E.Links par p coded) (hp : p i = some v) :
    E.Below i v ∧ coded v = true := by
  have lt : ∀ i u, par i = some u → (E.level u).val < (E.level i).val := by
    intro i u hi
    rw [(h.step i u hi).1]
    exact Nat.lt_succ_self _
  exact h.inheritPtr.ancestor (fun i => (E.level i).val) lt E.Below
    (fun i u hi => ⟨lt i u hi,(h.step i u hi).2⟩)
    (fun _ _ _ => below_trans) i v hp

variable [Fintype V] (E)

def vertices (i : I) := zone (E.net i) (E.pin i)
def mass (c : V → ℕ) (i : I) := volume c (E.vertices i)

lemma nonempty (i : I) : (E.vertices i).Nonempty :=
  ⟨_,(mem_zone _ _ _).mpr Reachable.rfl⟩

lemma distinct (i j : I) (he : E.level i = E.level j) (hne : i ≠ j) :
    Disjoint (E.vertices i) (E.vertices j) := by
  unfold vertices net
  rw [← he]
  exact Q.separate σ _ (fun hr => hne (E.unique i j he hr))

lemma mass_pos (c : V → ℕ) (hc : ∀ z, 1 ≤ c z) (i : I) : 0 < E.mass c i :=
  sum_pos (fun x _ => hc x) (E.nonempty i)

lemma mass_le (c : V → ℕ) (i : I) : E.mass c i ≤ ∑ z, c z :=
  sum_le_sum_of_subset (subset_univ _)

variable [Fintype I]

lemma level_mass (c : V → ℕ) (k : Fin (Q.m+1)) :
    ∑ i ∈ univ.filter (fun i => E.level i = k), E.mass c i ≤ ∑ z, c z := by
  classical
  exact level_volume univ c E.vertices E.level (fun i => subset_univ _) E.distinct k

variable [DecidableEq I] {E}

/-- Distinct entered children inject into the zones cut from the
maximal parent interval. This also covers a partial set of children. -/
theorem Links.fan (h : E.Links par p coded) (hQ : Q.Valid) (hr : Q.rootOK σ) (v : I) :
    (univ.filter fun i => par i = some v).card ≤ 1 + Q.L*Q.N^16 := by
  classical
  let S := univ.filter fun i => par i = some v
  by_cases hs : S.Nonempty
  · obtain ⟨u,hu⟩ := hs
    have hstep := (h.step u v (mem_filter.mp hu).2).1
    have hk : (E.level v).val < Q.m := by have := (E.level u).isLt; omega
    obtain ⟨Z,hZ,hin⟩ := Q.child_bound hQ σ hr _ (E.route v) _ hk
    refine le_trans (b := Z.card) ?_ hZ
    apply card_le_card_of_injOn E.vertices
    · intro i hi
      obtain ⟨hd,hc⟩ := h.step i v (mem_filter.mp hi).2
      unfold vertices net
      rw [hd,← Q.sibling_graph σ _ hc]
      exact hin _ (E.route i) hc
    · intro i hi j hj he
      have hd := (h.step i v (mem_filter.mp hi).2).1
      have hd' := (h.step j v (mem_filter.mp hj).2).1
      apply E.unique i j (Fin.ext (hd.trans hd'.symm))
      apply (mem_zone _ _ _).mp
      change E.pin j ∈ E.vertices i
      rw [he]
      exact (mem_zone _ _ _).mpr Reachable.rfl
  · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hs)).le.trans (Nat.zero_le _)

end Entries
end PathPrinting.Forest.CutPlan
