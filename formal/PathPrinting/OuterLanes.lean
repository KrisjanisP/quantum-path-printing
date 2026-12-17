module

public import PathPrinting.BallPrint

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Locality Balls

def Packed {d : ℕ} (f : Span d → ℝ) (i j k : ℕ) (x : ℝ) :=
  (i = j ∧ x = 0) ∨ ∃ h : i < j, ∃ b : j ≤ d, Layers f ⟨i,j,h,b⟩ k x

variable {d k r u : ℕ} {x y : ℝ} {f : Span d → ℝ} {I : Span d}

theorem Packed.children (hl : Packed f I.left r k x) (hr : Packed f u I.right k y)
    (hu : r ≤ u) : Layers f I k (x+y) := by
  have extend {J K : Span d} {z : ℝ} (h : Layers f J k z)
      (hl : K.left ≤ J.left) (hr : J.right ≤ K.right) : Layers f K k z := by
    obtain ⟨groups,hg,hz⟩ := h
    refine ⟨groups,?_,hz⟩
    intro a
    refine ⟨(hg a).1,?_⟩
    intro L hL
    obtain ⟨hleft,hright⟩ := (hg a).2 L hL
    exact ⟨hl.trans hleft,hright.trans hr⟩
  rcases hl with ⟨hl, hx⟩ | ⟨hl, bl, hx⟩ <;>
    rcases hr with ⟨hr, hy⟩ | ⟨hr, br, hy⟩
  · simpa only [hx, hy, zero_add] using Layers.zero f I k
  · simpa only [hx, zero_add] using extend (K := I) hy (hl.le.trans hu) le_rfl
  · simpa only [hy, add_zero] using extend (K := I) hx le_rfl (hu.trans hr.le)
  · let J : Span d := ⟨I.left,u,hl.trans_le hu,hr.le.trans br⟩
    have hJ : Layers f J k x := extend hx le_rfl hu
    exact hJ.siblings hy rfl rfl rfl

theorem Packed.layers (h : Packed f I.left I.right k x) : Layers f I k x := by
  rcases h with ⟨h, _⟩ | ⟨_, _, h⟩
  · exact (I.lt.ne h).elim
  · cases I
    exact h

end PathPrinting.Blocks.Outer
