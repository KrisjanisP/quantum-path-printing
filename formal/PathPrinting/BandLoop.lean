module

public import PathPrinting.BandJump

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Flow Confidence BandTest
open scoped GraphFlow

variable {V S : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
  {p : G.Walk x y} {N : Net V G.edgeSet} {T : BandTest V S}
  {F : G.edgeSet → ℝ} {f : V → ℝ} {μ : PMF (Option G.edgeSet)}
  {z w γ ε η t hat : ℝ}

/-- Every accurate proposal on the old path is surrounded. When the
proposal is off the path the conclusion still guarantees a true bracket. -/
def Narrow (p : G.Walk x y) (g : ℕ → ℝ) (z w : ℝ) (a b : V) :=
  a ≠ b ∧ ∃ i j, i < j ∧ j ≤ p.length ∧ p.getVert i = a ∧ p.getVert j = b ∧
    (j:ℝ)-i ≤ 6*w ∧
    ∀ k ≤ p.length, |z-g k| ≤ w/8 →
      i < k ∧ k < j ∧ 3*w/4 ≤ (k:ℝ)-i ∧ (k:ℝ)-i ≤ 3*w ∧
        3*w/4 ≤ (j:ℝ)-k ∧ (j:ℝ)-k ≤ 3*w

def jumpRisk (γ w n r ε : ℝ) (m : ℕ) :=
  2*(lossRate γ w n r ε + (1-hitRate γ w n)^m)

theorem Bracket.narrow (h : Bracket p N F f T μ w γ ε η)
    (hw : 64 ≤ w) (hs : 128*w ≤ t*hat) (hr : |hat-energy F| ≤ w/8)
    (hl : t*hat ≤ z) (hu : z ≤ (1-t)*hat)
    (hd : (p.length:ℝ) - energy F ≤ w/100) (he : ε + η ≤ hitRate γ w p.length)
    (m : ℕ) (s : S) (next : V → S) :
    miss (T.jump N μ z w m s next)
      (fun u => u ∈ some '' {ab | Narrow p (voltage p f) z w ab.1 ab.2}) ≤
      jumpRisk γ w p.length (energy F) (ε+η) m := by
  obtain ⟨hl',hu'⟩ := steering_internal hw hs hr hl hu
  have hhalf : (p.length:ℝ) - energy F ≤ w/2 := by linarith
  apply T.jump_miss N μ z w m s next _ _ (Narrow p (voltage p f) z w)
    (fun _ _ h => h.1) (h.miss_band hl' hhalf he m s) (h.miss_band hu' hhalf he m)
  rintro a ⟨_,i,hi,hai⟩ b ⟨_,j,hj,hbj⟩
  have hh := h.profile.loop_order hw hd hi hj
  refine ⟨?_,i,j,hh.1,hj.1,hai.symm,hbj.symm,hh.2,?_⟩
  · unfold vertex
    rw [hai,hbj]
    exact (ordered_of_lt h.shortest hh.1 hj.1).1
  · exact fun _ hk hz => h.profile.surround hw hd hi hj hk hz

end PathPrinting.Electrical
