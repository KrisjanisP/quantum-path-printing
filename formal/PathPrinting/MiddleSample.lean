module

public import PathPrinting.Balanced
public import PathPrinting.TreeCurrent
public import PathPrinting.Precision

@[expose] public section
noncomputable section

namespace PathPrinting.Forest

open SimpleGraph Slots GraphFlow
open scoped PathPrinting.GraphFlow

variable {V D : Type} [Fintype V] [Fintype D] {G : SimpleGraph V}

theorem sample_balanced (L : Layout V Bool G.edgeSet D) (hG : G.IsAcyclic)
    (hor : IsOrientation G L.G) (p : G.Walk (L.pin true) (L.pin false))
    (hp : p.length = G.dist (L.pin true) (L.pin false)) (hl : 0 < p.length)
    (h : ℝ) (hlo : (p.length:ℝ)/2 ≤ h) (hhi : h ≤ 4*p.length)
    (J a : ℕ) (hJ : 2 ≤ J) (c : V → ℝ) (hv : L.Valid c h)
    (hc : ∀ v, 0 ≤ c v)
    (herr : 2*‖L.twoState h J 1‖ + 2/(2:ℝ)^a ≤ 1/100) :
    7/100 ≤ Events.outcome (edgeTag Bool G.edgeSet D)
      (L.finiteMinus (precisionBits J a) (precisionStages J a) h J)
      (some '' (↑(middle p) : Set G.edgeSet)) := by
  classical
  have hlr : 0 < (p.length : ℝ) := by exact_mod_cast hl
  have hh : 0 < h := by linarith
  obtain ⟨F, hF, henergy, hsq⟩ :=
    exists_electric_eq_path G L.G hor hG p (p.isPath_of_length_eq_dist hp)
  have hcard : (p.length : ℝ) ≤ 2 * ((middle p).card : ℝ) := by
    exact_mod_cast middle_card p hp
  have hmass : edgeLaw h F (some '' (↑(middle p) : Set G.edgeSet)) =
      ((middle p).card : ℝ) * (h/(h+(p.length:ℝ))^2) := by
    have hset (e : G.edgeSet) :
        some e ∈ (some '' (↑(middle p) : Set G.edgeSet)) ↔ e ∈ middle p := by simp
    have hnone : none ∉ (some '' (↑(middle p) : Set G.edgeSet)) := by simp
    simp only [edgeLaw, hset, hnone, ↓reduceIte, add_zero, ← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hs : ∀ e ∈ middle p, F e ^ 2 = 1 := by
      intro e he
      rw [hsq e, ite_eq_left (middle_step p e he).1]
    rw [henergy]
    calc
      _ = ∑ _e ∈ middle p, h/(h+(p.length:ℝ))^2 := by
        apply Finset.sum_congr rfl
        intro e he
        rw [hs e he]
        ring
      _ = _ := by simp
  have hquad : 4*(h+(p.length:ℝ))^2 ≤ 25*(p.length:ℝ)*h := by
    nlinarith [mul_nonneg (show 0 ≤ 4*h-(p.length:ℝ) by linarith)
      (show 0 ≤ 4*(p.length:ℝ)-h by linarith)]
  have hcoeff : 4/(25*(p.length:ℝ)) ≤ h/(h+(p.length:ℝ))^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [hquad]
  have hmul := mul_le_mul_of_nonneg_left hcoeff (show 0 ≤ ((middle p).card : ℝ) by positivity)
  have hbase : 2/25 ≤ ((middle p).card : ℝ) * (4/(25*(p.length:ℝ))) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < 25*(p.length:ℝ))).2
    nlinarith [hcard]
  have hlaw : 2/25 ≤ edgeLaw h F (some '' (↑(middle p) : Set G.edgeSet)) := by
    rw [hmass]
    linarith
  have hsamp := L.precision_finiteMinus_sample J a hJ c h hh hv hc F hF
    (some '' (↑(middle p) : Set G.edgeSet))
  have ha := (abs_le.mp hsamp).1
  linarith

end PathPrinting.Forest
