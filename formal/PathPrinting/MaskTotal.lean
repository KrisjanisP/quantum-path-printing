module

public import PathPrinting.MaskFull

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin.Grid
open Kruskal Electrical SimpleGraph Paid

def scale (w i : ℕ) := 4*up (w+1)*2^i

theorem scale_binary (w i : ℕ) : BinaryHeight (scale w i) := by
  have hl : BinaryHeight (up (w+1)*2^i) := BinaryHeight.scale ⟨i,rfl⟩ _
  rw [scale,mul_assoc]
  exact hl.scale 2

variable {b n w : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}

/-- Convert a first reliable dyadic crossing to a legal scale index.
The upper index bound uses only n and the supplied width. -/
theorem scale_measured (hw : Bounded (core G x y) w) (hne : x ≠ y)
    (hr : G.Reachable x y) (hn : 32*(w+1)*n ≤ 2^b)
    (e : ℕ → ℝ) (he : ∀ i, GraphFlow.Accurate G x y ((2:ℝ)^i) (1/25) (e i)) :
    ∃ i ≤ b, 1/2 ≤ e i ∧ (∀ j < i, e j < 1/2) ∧ Near G x y (scale w i) ∧
      scale w i ≤ 32*(w+1)*G.dist x y ∧ scale w i ≤ 2^b := by
  obtain ⟨p,hp,hd⟩ := hr.exists_path_of_dist
  obtain ⟨i,hi,hlt,hl,hu⟩ := hw.scale le_rfl ⟨p,hp,p.start_mem_support⟩
    ⟨p,hp,p.end_mem_support⟩ (B := up (w+1)) (by exact_mod_cast le_up (w+1)) hne hr e he
  have h₁ : G.dist x y ≤ scale w i := by unfold scale; exact_mod_cast hl
  have h₂ : scale w i ≤ 16*up (w+1)*G.dist x y := by unfold scale; exact_mod_cast hu
  have h₃ : scale w i ≤ 32*(w+1)*G.dist x y := by
    have := up_le (m := w+1) (by omega)
    exact h₂.trans (Nat.mul_le_mul_right _ (by omega))
  have h₄ : G.dist x y ≤ n := hd ▸ (by simpa using hp.length_lt.le : p.length ≤ n)
  have h₅ := h₃.trans ((Nat.mul_le_mul_left _ h₄).trans hn)
  have h₆ : 2^i ≤ scale w i := Nat.le_mul_of_pos_left _ (by unfold up; positivity)
  refine ⟨i,?_,hi,hlt,⟨p,hd.trans_le h₁⟩,h₃,h₅⟩
  exact le_of_not_gt fun h => (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) h).not_ge (h₆.trans h₅)

/-- A distance-free precision test using only the public multiplier
of the initial probe height. -/
theorem voltage {c : Grid} {θ : ℝ} (hθ : 0 ≤ θ)
    (hs : c.J ≤ 32*(c.w+1)*G.dist x y)
    (ht : 12800*((c.w:ℝ)+1)^2*c.factor*θ ≤ 1) :
    ((c.w:ℝ)+1)*(400*c.L*θ) ≤ G.dist x y := by
  have h : (c.J:ℝ) ≤ 32*(c.w+1:ℝ)*G.dist x y := by exact_mod_cast hs
  rw [L,Nat.cast_mul]
  calc
    _ ≤ ((c.w:ℝ)+1)*(400*(c.factor*(32*(c.w+1:ℝ)*G.dist x y))*θ) := by gcongr
    _ = 12800*((c.w:ℝ)+1)^2*c.factor*θ*G.dist x y := by ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (G.dist x y))

end PathPrinting.Blocks.Thin.Grid
