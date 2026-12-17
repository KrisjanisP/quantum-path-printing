module

public import PathPrinting.MiddleSample
public import PathPrinting.Profile
public import PathPrinting.Schedule

@[expose] public section
noncomputable section

namespace PathPrinting.Forest

open Slots SimpleGraph
open scoped PathPrinting.GraphFlow

variable {V D : Type} [Fintype V] [Fintype D] {G : SimpleGraph V}

def longClock (i : ℕ) := 1024 * Schedule.tick i

lemma longClock_ge (i : ℕ) : 2 ≤ longClock i := by
  have h := Schedule.tick_ge i
  dsimp [longClock]
  omega

noncomputable def minus (L : Layout V Bool G.edgeSet D) (h : ℝ) (i : ℕ) :=
  L.finiteMinus (precisionBits (longClock i) 17) (precisionStages (longClock i) 17)
    h (longClock i)

lemma minus_norm (L : Layout V Bool G.edgeSet D) (h : ℝ) (i : ℕ) :
    ‖minus L h i‖ ≤ 1 := by
  have hj : (2:ℝ) ≤ longClock i := by exact_mod_cast longClock_ge i
  have hs := signs_norm_le (E := G.edgeSet) (D := D) (-1) (Or.inr rfl)
  exact L.finiteState_norm_le (precisionBits (longClock i) 17)
    (precisionStages (longClock i) 17) h scale (1-1/(longClock i : ℝ))
    ∅ (signs (-1)) (le_of_lt (clock_z hj).1) (le_of_lt (clock_z hj).2) hs

theorem fixed_plus (L : Layout V Bool G.edgeSet D) (c : V → ℝ) (z : V)
    (H h : ℝ) (i : ℕ) (hh : 0 < h) (hhH : h ≤ 16*H)
    (hc : ∀ v, 0 ≤ c v) (hv : L.Valid c h) (hor : GraphFlow.IsOrientation G L.G)
    (hx : G.Reachable z (L.pin true)) (hy : G.Reachable z (L.pin false))
    (hvol : H * OnePin.mass (cut G z c) ≤ (Schedule.tick i:ℝ)^2) :
    ‖L.twoState h (longClock i) 1‖^2 ≤ 1/65536 ∧
      2*‖L.twoState h (longClock i) 1‖ + 2/(2:ℝ)^17 ≤ 1/100 := by
  have hj : (2:ℝ) ≤ longClock i := by exact_mod_cast longClock_ge i
  have hm : 0 ≤ OnePin.mass (cut G z c) :=
    Finset.sum_nonneg (fun v _ => cut_nonneg G z c hc v)
  have hb := L.component_indicator_bound c z h (longClock i) hh hj hc hv hor
    (le_refl G) hx hy
  have hnum : h * OnePin.mass (cut G z c) ≤ 16*(Schedule.tick i:ℝ)^2 := by
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hhH)]
  have hclock : (longClock i : ℝ) = 1024 * (Schedule.tick i : ℝ) := by
    simp [longClock]
  have hsquare : ‖L.twoState h (longClock i) 1‖^2 ≤ 1/65536 := by
    have hd := (le_div_iff₀ (show 0 < 2*(longClock i : ℝ)^2 by positivity)).mp hb
    have hden : 2*(longClock i : ℝ)^2 = 2097152*(Schedule.tick i : ℝ)^2 := by
      rw [hclock]
      ring
    rw [hden] at hd
    have ht : 0 < (Schedule.tick i : ℝ)^2 := by
      have ht' : (0:ℝ) < Schedule.tick i := by
        have := Schedule.tick_ge i
        exact_mod_cast (show 0 < Schedule.tick i by omega)
      positivity
    have hm' : ‖L.twoState h (longClock i) 1‖^2 * (Schedule.tick i : ℝ)^2 ≤
        (1/65536 : ℝ) * (Schedule.tick i : ℝ)^2 := by nlinarith
    exact le_of_mul_le_mul_right hm' ht
  refine ⟨hsquare, ?_⟩
  have hn := norm_nonneg (L.twoState h (longClock i) 1)
  norm_num
  nlinarith

theorem fixed_signal (L : Layout V Bool G.edgeSet D) (c : V → ℝ) (h : ℝ)
    (i : ℕ) (hh : 0 < h) (hc : ∀ v, 0 ≤ c v) (hv : L.Valid c h)
    (hor : GraphFlow.IsOrientation G L.G) (hG : G.IsAcyclic)
    (p : G.Walk (L.pin true) (L.pin false)) (hp : p.IsPath)
    (hplus : ‖L.twoState h (longClock i) 1‖^2 ≤ 1/65536)
    (e : ℝ) (he : |e - ‖minus L h i‖^2| ≤ 1/65536) :
    |e - h/(h + p.length)| ≤ 1/10000 := by
  have hj : (2:ℝ) ≤ longClock i := by exact_mod_cast longClock_ge i
  obtain ⟨F, hF, henergy, _⟩ := GraphFlow.exists_electric_eq_path G L.G hor hG p hp
  have hs := L.signal c h (longClock i) hh hj hv hc F hF
  rw [henergy] at hs
  have hd := precision_delta (longClock i) 17 (longClock_ge i)
  have hf := L.finiteTwoState_sq_error (precisionBits (longClock i) 17)
    (precisionStages (longClock i) 17) h (longClock i) (-1) hj (Or.inr rfl)
  change |‖minus L h i‖^2 - ‖L.twoState h (longClock i) (-1)‖^2| ≤ _ at hf
  apply abs_le.mpr
  have he' := abs_le.mp he
  have hf' := abs_le.mp hf
  norm_num at hd hf' he' hplus ⊢
  constructor <;> linarith

end PathPrinting.Forest
