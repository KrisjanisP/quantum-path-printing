module

public import PathPrinting.Regions
public import PathPrinting.Search
public import PathPrinting.FreshLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open SimpleGraph Slots Schedule

variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

theorem volume_zone {x : V} (hx : G.Reachable Q.root x) :
    Q.volume = ((∑ z ∈ zone G x, Q.c z : ℕ) : ℝ) := by
  classical
  rw [← zone_congr hx]
  simp [volume, OnePin.mass, cut, weight, zone, Finset.sum_filter]

def upper (i : Q.Clock) := (tick i)^2 / Q.H

theorem upper_spec {x : V} (hx : G.Reachable Q.root x) (i : Q.Clock)
    (hl : Q.volume ≤ (tick i : ℝ)^2 / Q.H)
    (hu : (tick i : ℝ)^2 / Q.H ≤ 1024*Q.volume) :
    (∑ z ∈ zone G x, Q.c z) ≤ Q.upper i ∧
      Q.upper i ≤ 1024 * (∑ z ∈ zone G x, Q.c z) := by
  have hH : (0 : ℝ) < Q.H := by exact_mod_cast Q.H_pos
  rw [Q.volume_zone hx] at hl hu
  have hleft : (∑ z ∈ zone G x, Q.c z) * Q.H ≤ (tick i)^2 := by
    exact_mod_cast (le_div_iff₀ hH).mp hl
  have hright : (tick i)^2 ≤ Q.H * (1024 * (∑ z ∈ zone G x, Q.c z)) := by
    have h := (div_le_iff₀ hH).mp hu
    exact_mod_cast (by nlinarith : (tick i : ℝ)^2 ≤
      (Q.H : ℝ) * (1024 * ((∑ z ∈ zone G x, Q.c z : ℕ) : ℝ)))
  exact ⟨(Nat.le_div_iff_mul_le (by have := Q.H_pos; omega)).2 hleft,
    Nat.div_le_of_le_mul hright⟩

theorem upper_wins {x : V} (hx : G.Reachable Q.root x) {k : ℕ}
    (e : Q.Observations k) (ω : Q.Samples) (hw : Q.Wins e ω) :
    ∃ i, Q.stop (Q.slice e none) = some i ∧
      (∑ z ∈ zone G x, Q.c z) ≤ Q.upper i ∧
      Q.upper i ≤ 1024 * (∑ z ∈ zone G x, Q.c z) := by
  obtain ⟨i, hs, hl, hu, _⟩ := hw
  exact ⟨i, hs, Q.upper_spec hx i hl hu⟩

end PathPrinting.Forest.Search
