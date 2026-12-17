module

public import PathPrinting.PortalRank

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open Kruskal Electrical SimpleGraph Locality Balls Paid Inspection

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
    {D σ γ : ℝ} {f : Span p.length → V → ℝ} {P : Settings} {d : V → ℕ} {w : ℕ}

theorem World.rank (h : World p P d D σ γ f) (hw : Bounded (core G s t) w)
    (I : Span p.length) : Bounded (core G (p.getVert I.left) (p.getVert I.right)) w := by
  have hr (k : ℕ) (hk : k ≤ p.length) : OnRoute G s t (p.getVert k) :=
    ⟨p,p.isPath_of_length_eq_dist h.shortest,Walk.mem_support_iff_exists_getVert.mpr ⟨k,rfl,hk⟩⟩
  exact hw.inherit le_rfl (hr _ (I.lt.le.trans I.bound)) (hr _ I.bound)

def spread (w h : ℕ) := extent w h*(32*(w+1))

/-- Local charge for solving the entire middle segment, including
adaptive restarts, calibration and output. -/
theorem World.portal {c : Sheet} {n U : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    {s t a b : Fin n} {p : G.Walk s t} {d : Fin n → ℕ}
    {f : Span p.length → Fin n → ℝ} (h : World p P d D σ γ f)
    (hw : Bounded (core G s t) c.w) (I : Span p.length) (z : c.Station n)
    (hf : c.Fits n) (hu : c.Limits n U P) (hD : (spread c.w c.h:ℝ) ≤ D)
    (hd : Near G (p.getVert I.left) (p.getVert I.right) c.H)
    (hl : c.H ≤ 32*(c.w+1)*I.len)
    (hs : Balanced G (p.getVert I.left) (p.getVert I.right) c.w (a,b)) :
    Meets (solve z P d G (p.getVert I.left) (p.getVert I.right) a b)
      (Delivered G a b) (price c.w c.h U D P*loadAt d f I) (hazard c.w c.h P) := by
  have he : ((extent c.w c.h*c.H:ℕ):ℝ) ≤ D*I.len := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg I.len))
    exact_mod_cast (show extent c.w c.h*c.H ≤ spread c.w c.h*I.len by
      rw [spread,mul_assoc]
      exact Nat.mul_le_mul_left _ hl)
  have hm : (c.H:ℝ) ≤ D*I.len := by
    refine le_trans ?_ he
    exact_mod_cast (Nat.le_add_right _ _).trans ((radius_ge c).trans (extent_le hf).1)
  exact (h.solve_meets I z hf hu (h.rank hw I) hd hs he).weaken (fun _ z => z)
    (h.local_le I hf U hm) (risk_le hf h.precise hu)

end PathPrinting.Blocks.Portal
