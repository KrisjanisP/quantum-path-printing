module

public import PathPrinting.LocalComponent
public import PathPrinting.Exit

@[expose] public section

noncomputable section

namespace PathPrinting.Forest

open SimpleGraph Slots
open scoped PathPrinting.GraphFlow BigOperators

variable {V D : Type} [Fintype V] [Fintype D] {G K : SimpleGraph V} {x : V}

def DiameterAt (G : SimpleGraph V) (x : V) (H : ℝ) : Prop :=
  ∀ a, G.Reachable x a → LocalRadius G a H

theorem filtered_target (hG : G.IsAcyclic) (hKG : K ≤ G)
    (L : Layout V Unit K.edgeSet D) (hx : G.Reachable x (L.pin ()))
    (c : V → ℝ) (H J : ℝ) (T : Set V) (e : ℝ)
    (hH : 1 ≤ H) (hJ : 2 ≤ J) (hc : ∀ v, 0 ≤ c v)
    (hv : L.Valid c H) (hor : GraphFlow.IsOrientation K L.G)
    (hd : DiameterAt G x H) (hvol : H * OnePin.mass (cut G x c) ≤ J^2)
    (ha : |e - L.oneReading H (4*J) T| ≤ 1/512) :
    e ≤ 1/8 ↔ ¬ ∃ y ∈ T, K.Reachable (L.pin ()) y := by
  classical
  have hr : LocalRadius K (L.pin ()) H := by
    intro y hy
    obtain ⟨w⟩ := hy
    let q := w.bypass.mapLe hKG
    have hq : q.IsPath := w.bypass_isPath.mapLe _
    have hyG : G.Reachable (L.pin ()) y := ⟨q⟩
    obtain ⟨p, hp, hl⟩ := hd (L.pin ()) hx y hyG
    have heq : q = p := Subtype.mk.inj (hG.subsingleton_path (L.pin ()) y |>.elim ⟨q, hq⟩ ⟨p, hp⟩)
    refine ⟨w.bypass, w.bypass_isPath, ?_⟩
    simpa [q, Walk.length_mapLe, ← heq] using hl
  have hm : OnePin.mass (cut K (L.pin ()) c) ≤ OnePin.mass (cut G x c) := by
    unfold OnePin.mass
    apply Finset.sum_le_sum
    intro v _
    by_cases hk : K.Reachable (L.pin ()) v
    · have hg : G.Reachable x v := hx.trans (by obtain ⟨w⟩ := hk; exact ⟨w.mapLe hKG⟩)
      simp [cut, hk, hg]
    · by_cases hg : G.Reachable x v
      · simpa [cut, hk, hg] using hc v
      · simp [cut, hk, hg]
  have hv' : H * OnePin.mass (cut K (L.pin ()) c) ≤ J^2 :=
    (mul_le_mul_of_nonneg_left hm (by linarith)).trans hvol
  exact L.local_target c H J T e hH hJ hc hv hor hr hv' ha

end PathPrinting.Forest
