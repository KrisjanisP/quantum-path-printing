module

public import PathPrinting.BallVoltage
public import PathPrinting.GraphFlow
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section
namespace PathPrinting.GraphFlow
open scoped BigOperators
open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private def variation (f : V → ℝ) {x y : V} (w : G.Walk x y) : ℝ :=
  (w.edges.map (fun e => Real.sqrt (PathEnergy.dropSq f e))).sum

omit [Fintype V] in
private lemma variation_bound (f : V → ℝ) {x y : V} (w : G.Walk x y) :
    |f x - f y| ≤ variation f w := by
  induction w with
  | nil => simp [variation]
  | @cons u v z h w ih =>
    simp only [variation, Walk.edges_cons, List.map_cons, List.sum_cons,
      PathEnergy.dropSq_mk, Real.sqrt_sq_eq_abs] at *
    exact (abs_sub_le (f u) (f v) (f z)).trans (add_le_add_right ih _)

omit [Fintype V] in
private lemma list_sqrt_bound (es : List (Sym2 V)) (f : V → ℝ) :
    ((es.map (fun e => Real.sqrt (PathEnergy.dropSq f e))).sum)^2 ≤
      (es.length : ℝ) * (es.map (PathEnergy.dropSq f)).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have he := PathEnergy.dropSq_nonneg f e
    have hs : 0 ≤ (es.map (PathEnergy.dropSq f)).sum := List.sum_nonneg (by
      intro a ha
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
      exact PathEnergy.dropSq_nonneg f e)
    have hsq := sq_nonneg ((es.length : ℝ) * Real.sqrt (PathEnergy.dropSq f e) -
      (es.map (fun e => Real.sqrt (PathEnergy.dropSq f e))).sum)
    have hroot := Real.sq_sqrt he
    by_cases hz : es.length = 0
    · have : es = [] := List.length_eq_zero_iff.mp hz
      subst es
      simpa using le_of_eq hroot
    · have hp : (0 : ℝ) < es.length := by exact_mod_cast Nat.pos_of_ne_zero hz
      have hm := mul_nonneg (show 0 ≤ (es.length : ℝ) + 1 by positivity) (sub_nonneg.mpr ih)
      have hg : 0 ≤ (es.length : ℝ) * (((es.length : ℝ) + 1) *
          (PathEnergy.dropSq f e + (es.map (PathEnergy.dropSq f)).sum) -
          (Real.sqrt (PathEnergy.dropSq f e) +
            (es.map (fun e => Real.sqrt (PathEnergy.dropSq f e))).sum)^2) := by
        rw [← hroot]
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        nlinarith [hsq, hm]
      exact (mul_nonneg_iff_of_pos_left hp).mp hg |> sub_nonneg.mp

local instance : DecidableEq G.edgeSet := Classical.decEq _

theorem mark_voltage (N : Flow.Net V G.edgeSet) (hN : IsOrientation G N)
    {x u v y : V} (l : G.Walk x u) (hadj : G.Adj u v) (r : G.Walk v y)
    (hp : (l.append (Walk.cons hadj r)).IsPath) (e : G.edgeSet)
    (he : e.val = s(u,v)) (F : G.edgeSet → ℝ) (hF : Flow.Electric N x y F)
    (hsmall : 16 * Flow.energy F ≤ ((l.append (Walk.cons hadj r)).length : ℝ))
    (hmark : ∀ z, Flow.UnitFlow N x y z → z e = 0 →
      ((l.append (Walk.cons hadj r)).length : ℝ) ≤ Flow.energy z) :
    ∃ w : V → ℝ, (∑ i ∈ ({e} : Finset G.edgeSet)ᶜ, (Flow.grad N w i)^2) ≤
      1 / ((l.append (Walk.cons hadj r)).length : ℝ) ∧
      ∀ a ∈ l.support, ∀ b ∈ r.support, 1/4 ≤ w a - w b := by
  classical
  let p := l.append (Walk.cons hadj r)
  let L : ℝ := p.length
  have hL : 0 < L := by
    dsimp [L, p]
    simp only [Walk.length_append, Walk.length_cons, Nat.cast_add, Nat.cast_one]
    positivity
  have hxy : x ≠ y := by
    intro h
    subst y
    have hn := Walk.isPath_iff_nil.mp hp
    have hh := hn.length_eq_zero
    dsimp [L, p] at hL
    rw [hh] at hL
    norm_num at hL
  obtain ⟨w, hw, hwclip, hwenergy⟩ := Flow.deletion_voltage hxy ({e} : Finset G.edgeSet) hL (by
    intro z hz hzero
    exact hmark z hz (hzero e (by simp)))
  refine ⟨w, hwenergy, ?_⟩
  have hE0 := Flow.energy_nonneg F
  have hcomp : 0 ≤ ∑ i ∈ ({e} : Finset G.edgeSet)ᶜ, (Flow.grad N w i)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hprod : Flow.energy F * (∑ i ∈ ({e} : Finset G.edgeSet)ᶜ, (Flow.grad N w i)^2) ≤ (1/4 : ℝ)^2 := by
    have hwenergy' : (∑ i ∈ ({e} : Finset G.edgeSet)ᶜ, (Flow.grad N w i)^2) ≤ 1 / L := by
      convert hwenergy using 1
    have hmul := mul_le_mul hsmall hwenergy' hcomp (by positivity : 0 ≤ L)
    have heq : L * (1 / L) = 1 := by field_simp
    rw [heq] at hmul
    nlinarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq ({e} : Finset G.edgeSet)ᶜ F (Flow.grad N w)
  have hpart : (∑ i ∈ ({e} : Finset G.edgeSet)ᶜ, (F i)^2) ≤ Flow.energy F := by
    unfold Flow.energy
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hsq : (∑ i ∈ ({e} : Finset G.edgeSet)ᶜ, F i * Flow.grad N w i)^2 ≤ (1/4 : ℝ)^2 :=
    hcs.trans ((mul_le_mul_of_nonneg_right hpart hcomp).trans hprod)
  have hsum : (∑ i ∈ ({e} : Finset G.edgeSet)ᶜ, F i * Flow.grad N w i) ≤ 1/4 := by nlinarith [sq_nonneg ((∑ i ∈ ({e} : Finset G.edgeSet)ᶜ, F i * Flow.grad N w i) + 1/4)]
  have hpair : 3/4 ≤ F e * Flow.grad N w e := by
    have ht := hF.1 w
    rw [← Finset.sum_add_sum_compl ({e} : Finset G.edgeSet)] at ht
    simp only [Finset.sum_singleton] at ht
    linarith
  have hfabs := Flow.electric_current_abs_le_one hF e
  have hgrad : 3/4 ≤ |Flow.grad N w e| := by
    have hh := le_abs_self (F e * Flow.grad N w e)
    rw [abs_mul] at hh
    have hm := mul_le_mul_of_nonneg_right hfabs (abs_nonneg (Flow.grad N w e))
    nlinarith
  have hed : |w u - w v| = |Flow.grad N w e| := by
    have hor := hN e
    rw [he] at hor
    have hh := (Sym2.mk_eq_mk_iff (p := (N.tail e, N.head e)) (q := (u,v))).mp hor
    rcases hh with hh | hh
    · have h1 := congrArg Prod.fst hh
      have h2 := congrArg Prod.snd hh
      change N.tail e = u at h1
      change N.head e = v at h2
      simp [Flow.grad, h1, h2]
    · have h1 := congrArg Prod.fst hh
      have h2 := congrArg Prod.snd hh
      change N.tail e = v at h1
      change N.head e = u at h2
      simp [Flow.grad, h1, h2, abs_sub_comm]
  have hgap : 3/4 ≤ |w u - w v| := hed ▸ hgrad
  have hlist : (l.edges.map (PathEnergy.dropSq w)).sum +
      (r.edges.map (PathEnergy.dropSq w)).sum ≤
      ∑ i ∈ ({e} : Finset G.edgeSet)ᶜ, (Flow.grad N w i)^2 := by
    have hs : (p.edges.map (PathEnergy.dropSq w)).sum ≤ PathEnergy.energy G w := by
      rw [← List.sum_toFinset _ hp.isTrail.edges_nodup]
      unfold PathEnergy.energy
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => PathEnergy.dropSq_nonneg w i)
      intro i hi
      exact (@SimpleGraph.mem_edgeFinset V G i G.fintypeEdgeSet).mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp hi))
    rw [← grad_energy G N hN w] at hs
    unfold Flow.energy at hs
    rw [← Finset.sum_add_sum_compl ({e} : Finset G.edgeSet)] at hs
    simp only [Finset.sum_singleton] at hs
    have heq : (Flow.grad N w e)^2 = PathEnergy.dropSq w s(u,v) := by
      rw [← he, ← hN e, PathEnergy.dropSq_mk]
      rfl
    rw [heq] at hs
    dsimp [p] at hs
    simp only [Walk.edges_append, Walk.edges_cons, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons] at hs
    linarith
  have hv : variation w l + variation w r ≤ 1 := by
    have hs := list_sqrt_bound (l.edges ++ r.edges) w
    simp only [List.map_append, List.sum_append, List.length_append, Walk.length_edges] at hs
    change (variation w l + variation w r)^2 ≤ _ at hs
    have hlen : ((l.length + r.length : ℕ) : ℝ) ≤ L := by
      dsimp [L, p]
      simp only [Walk.length_append, Walk.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    have hc : 0 ≤ ∑ i ∈ ({e} : Finset G.edgeSet)ᶜ, (Flow.grad N w i)^2 := hcomp
    have hb : (variation w l + variation w r)^2 ≤ 1 := by
      calc
        _ ≤ ((l.length + r.length : ℕ) : ℝ) *
            ((l.edges.map (PathEnergy.dropSq w)).sum + (r.edges.map (PathEnergy.dropSq w)).sum) := hs
        _ ≤ L * (∑ i ∈ ({e} : Finset G.edgeSet)ᶜ, (Flow.grad N w i)^2) :=
          mul_le_mul hlen hlist (by
            apply add_nonneg <;> apply List.sum_nonneg <;>
              intro q hq <;> obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq <;>
              exact PathEnergy.dropSq_nonneg w i) (le_of_lt hL)
        _ ≤ L * (1 / L) := mul_le_mul_of_nonneg_left (by convert hwenergy using 1) (le_of_lt hL)
        _ = 1 := by field_simp
    nlinarith
  have hx := variation_bound w l
  have hy := variation_bound w r
  have hd : 0 ≤ w u - w v := by
    have hx' := le_abs_self (w x - w u)
    have hy' := le_abs_self (w v - w y)
    linarith
  have hd' : 3/4 ≤ w u - w v := by rwa [abs_of_nonneg hd] at hgap

  intro a ha b hb
  have hla := variation_bound w (l.takeUntil a ha)
  have hal := variation_bound w (l.dropUntil a ha)
  have hrb := variation_bound w (r.takeUntil b hb)
  have hbr := variation_bound w (r.dropUntil b hb)
  have hlvar : variation w (l.takeUntil a ha) + variation w (l.dropUntil a ha) = variation w l := by
    have ht := congrArg (variation w) (l.take_spec ha)
    simpa only [variation, Walk.edges_append, List.map_append, List.sum_append] using ht
  have hrvar : variation w (r.takeUntil b hb) + variation w (r.dropUntil b hb) = variation w r := by
    have ht := congrArg (variation w) (r.take_spec hb)
    simpa only [variation, Walk.edges_append, List.map_append, List.sum_append] using ht
  have h1 := le_abs_self (w x - w a)
  have h2 := le_abs_self (w u - w a)
  have h3 := le_abs_self (w b - w v)
  have h4 := le_abs_self (w b - w y)
  rw [abs_sub_comm (w u) (w a)] at h2
  rw [abs_sub_comm (w b) (w v)] at h3
  linarith

end PathPrinting.GraphFlow
