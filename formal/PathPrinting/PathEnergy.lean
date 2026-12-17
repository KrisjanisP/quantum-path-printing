module

public import PathPrinting.OnePin
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

noncomputable section

namespace PathPrinting.PathEnergy

open scoped BigOperators
open SimpleGraph

variable {V : Type*}

def dropSq (f : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun a b => (f a - f b)^2, by intro a b; ring⟩

@[simp] lemma dropSq_mk (f : V → ℝ) (a b : V) :
    dropSq f s(a,b) = (f a - f b)^2 := by simp [dropSq]

lemma dropSq_nonneg (f : V → ℝ) (e : Sym2 V) : 0 ≤ dropSq f e := by
  induction e using Sym2.ind with | _ a b => exact sq_nonneg _

variable [Fintype V]

def energy (G : SimpleGraph V) (f : V → ℝ) : ℝ := by
  classical
  exact ∑ e ∈ G.edgeFinset, dropSq f e

lemma energy_nonneg (G : SimpleGraph V) (f : V → ℝ) : 0 ≤ energy G f := by
  classical
  exact Finset.sum_nonneg fun e _ => dropSq_nonneg f e

lemma energy_one (G : SimpleGraph V) : energy G (fun _ => 1) = 0 := by
  classical
  unfold energy
  apply Finset.sum_eq_zero
  intro e _
  induction e using Sym2.ind with | _ a b => simp

omit [Fintype V] in
lemma walk_list_bound (G : SimpleGraph V) (f : V → ℝ) {x y : V} (w : G.Walk x y) :
    (f x - f y)^2 ≤ (w.length : ℝ) * (w.edges.map (dropSq f)).sum := by
  induction w with
  | nil => simp
  | @cons u v z h w ih =>
    simp only [Walk.edges_cons, List.map_cons, List.sum_cons, dropSq_mk,
      Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have hs : 0 ≤ (w.edges.map (dropSq f)).sum := List.sum_nonneg (by
      intro a ha
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
      exact dropSq_nonneg f e)
    have hn : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
    have hsq := sq_nonneg ((w.length : ℝ) * (f u - f v) - (f v - f z))
    by_cases hz : w.length = 0
    · simp [hz] at ih ⊢
      have heq : f v = f z := sub_eq_zero.mp ih
      rw [← heq]
      linarith
    · have hp : (0 : ℝ) < w.length := by exact_mod_cast Nat.pos_of_ne_zero hz
      have hm := mul_nonneg (show 0 ≤ (w.length : ℝ) + 1 by linarith) (sub_nonneg.mpr ih)
      have hg : 0 ≤ (w.length : ℝ) * (((w.length : ℝ) + 1) *
          ((f u - f v)^2 + (w.edges.map (dropSq f)).sum) - (f u - f z)^2) := by
        nlinarith [hsq, hm]
      exact (mul_nonneg_iff_of_pos_left hp).mp hg |> sub_nonneg.mp

lemma walk_bound (G : SimpleGraph V) (f : V → ℝ) {x y : V} (w : G.Walk x y)
    (hw : w.IsPath) : (f x - f y)^2 ≤ (w.length : ℝ) * energy G f := by
  classical
  have hsub : w.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    exact SimpleGraph.mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hsum : (w.edges.map (dropSq f)).sum ≤ energy G f := by
    rw [← List.sum_toFinset _ hw.isTrail.edges_nodup]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => dropSq_nonneg f e)
  exact (walk_list_bound G f w).trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))

/-- Every vertex has a simple path from the pin of length at most H. -/
def RadiusBound (G : SimpleGraph V) (x : V) (H : ℝ) : Prop :=
  ∀ y, ∃ w : G.Walk x y, w.IsPath ∧ (w.length : ℝ) ≤ H

lemma radius_path_bound (G : SimpleGraph V) (x : V) (H : ℝ)
    (hradius : RadiusBound G x H) (f : V → ℝ) (y : V) :
    (f x - f y)^2 ≤ H * energy G f := by
  obtain ⟨w, hw, hlen⟩ := hradius y
  exact (walk_bound G f w hw).trans
    (mul_le_mul_of_nonneg_right hlen (energy_nonneg G f))

/-- The calibration theorem specialized to actual graph Dirichlet energy. -/
theorem calibrated_volume_graph (G : SimpleGraph V) (c : V → ℝ)
    (x : V) (f : V → ℝ) (H J estimate : ℝ)
    (hH : 1 ≤ H) (hJ : 2 ≤ J) (hc : ∀ v, 0 ≤ c v)
    (hm : 1 ≤ OnePin.mass c) (hradius : RadiusBound G x H)
    (hmin : OnePin.Minimizer H (OnePin.clockTau J) c (energy G) x ∅ f)
    (hacc : |estimate - OnePin.reading H (OnePin.clockTau J) c (energy G) x f| ≤ 1/512)
    (hstop : estimate ≤ 1/128)
    (hprev : J = 2 ∨ ∃ g e, 2 ≤ J/2 ∧
      OnePin.Minimizer H (OnePin.clockTau (J/2)) c (energy G) x ∅ g ∧
      |e - OnePin.reading H (OnePin.clockTau (J/2)) c (energy G) x g| ≤ 1/512 ∧
      1/128 < e) :
    H * OnePin.mass c ≤ J^2 ∧ J^2 ≤ 1024 * H * OnePin.mass c ∧
      7/8 ≤ f x ∧ ∀ y, 1/2 ≤ f y := by
  exact OnePin.calibrated_volume c (energy G) x f estimate hH hJ hc hm
    (energy_one G) (energy_nonneg G f) (radius_path_bound G x H hradius f)
    hmin hacc hstop hprev

/-- An accurate threshold test at clock 4J is equivalent to absence of targets. -/
theorem estimated_target_iff_empty (G : SimpleGraph V) (c : V → ℝ)
    (x : V) (T : Set V) (f : V → ℝ) (H J estimate : ℝ)
    (hH : 1 ≤ H) (hJ : 2 ≤ J) (hc : ∀ v, 0 ≤ c v)
    (hradius : RadiusBound G x H) (hvolume : H * OnePin.mass c ≤ J^2)
    (hmin : OnePin.Minimizer H (OnePin.clockTau (4*J)) c (energy G) x T f)
    (hacc : |estimate - OnePin.reading H (OnePin.clockTau (4*J)) c (energy G) x f| ≤ 1/512) :
    estimate ≤ 1/8 ↔ T = ∅ := by
  constructor
  · intro hest
    by_contra ht
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr ht
    have hl := OnePin.present_minimum_gap c (energy G) x y T f hH hJ hc hy
      (radius_path_bound G x H hradius f y) hmin
    have ha := (abs_le.mp hacc).1
    linarith
  · intro ht
    subst T
    have hu := OnePin.absent_gap c (energy G) x f hH hJ hc (energy_one G) hvolume hmin
    have ha := (abs_le.mp hacc).2
    linarith

end PathPrinting.PathEnergy
