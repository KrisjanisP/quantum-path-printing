module

public import PathPrinting.PortalPublic
public import PathPrinting.MaskTotal
public import PathPrinting.BallOrder

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Kruskal Electrical SimpleGraph Locality Balls Paid Inspection Portal Thin.Grid

variable {n w b : ℕ} {G : SimpleGraph (Fin n)} {s t : Fin n} {p : G.Walk s t}
    {P : Settings} {d : Fin n → ℕ} {D σ γ : ℝ} {f : Span p.length → Fin n → ℝ}

def gauge (P : Settings) (d : Fin n → ℕ) (G : SimpleGraph (Fin n)) (x y : Fin n) (b : ℕ) :=
  seek (fun j => (P.calibrate G d x y (2^j)).send Prod.snd) (b+1) 0

/-- Constraints on a reported dyadic exponent. The b-bit check
permits using a public finite table of stations. -/
structure ScaleAt (G : SimpleGraph (Fin n)) (x y : Fin n) (w b i : ℕ) : Prop where
  fitted : scale w i ≤ 2^b
  near : Near G x y (scale w i)
  upper : scale w i ≤ 32*(w+1)*G.dist x y

theorem scale_of_interval (h : World p P d D σ γ f) (I : Span p.length)
    (hn : 32*(w+1)*n ≤ 2^b) {i : ℕ} {r : ℝ}
    (h₁ : r ≤ I.len) (h₂ : (I.len:ℝ) ≤ (w+1:ℝ)*r)
    (hi : max 1 r/2 ≤ (2:ℝ)^i ∧ (2:ℝ)^i ≤ 4*max 1 r) :
    ScaleAt G (p.getVert I.left) (p.getVert I.right) w b i := by
  have hl : (1:ℝ) ≤ I.len := by exact_mod_cast I.pos
  have hh : max 1 r ≤ I.len := max_le hl h₁
  have hl' : (I.len:ℝ) ≤ 4*Thin.up (w+1)*(2:ℝ)^i := calc
    _ ≤ (w+1:ℝ)*r := h₂
    _ ≤ (w+1:ℝ)*(4*(2:ℝ)^i) := mul_le_mul_of_nonneg_left
      (by linarith [hi.1,le_max_right (1:ℝ) r,show (0:ℝ) < 2^i by positivity]) (by positivity)
    _ ≤ (Thin.up (w+1):ℝ)*(4*(2:ℝ)^i) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Thin.le_up (w+1)) (by positivity)
    _ = _ := by ring
  have hlo : I.len ≤ scale w i := by unfold scale; exact_mod_cast hl'
  have hi' : 2^i ≤ 4*I.len := by exact_mod_cast (hi.2.trans (mul_le_mul_of_nonneg_left hh (by norm_num)))
  have hhi : scale w i ≤ 32*(w+1)*I.len := by
    unfold scale
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (up_le (by omega : 1 ≤ w+1))) hi').trans_eq
      (by ring)
  have hlen : I.len ≤ n := (Nat.sub_le _ _).trans (I.bound.trans
    (by simpa using (p.isPath_of_length_eq_dist h.shortest).length_lt.le))
  obtain ⟨q,_,hq⟩ := GraphFlow.segment_exists p I.lt.le I.bound
  exact ⟨hhi.trans ((Nat.mul_le_mul_left _ hlen).trans hn),⟨q,hq.trans_le hlo⟩,
    by rw [h.length I]; exact hhi⟩

end PathPrinting.Blocks.Outer
