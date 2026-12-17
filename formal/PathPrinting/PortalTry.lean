module

public import PathPrinting.PortalWorld
public import PathPrinting.PortalSetup

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open Kruskal Electrical SimpleGraph Locality Balls Paid Inspection

variable {c : Sheet} {n U : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} {s t a b : Fin n}
    {p : G.Walk s t} {D σ γ : ℝ} {f : Span p.length → Fin n → ℝ}
    {P : Settings} {d : Fin n → ℕ}

/-- A bound for both the tuned radius and the canopy requirement. -/
def extent (w h : ℕ) := 4*(1+(w+1)*Sheet.lengthFactor w h)

omit [NeZero n] in
theorem extent_le (h : c.Fits n) :
    radius c ≤ extent c.w c.h*c.H ∧ 4*c.L ≤ extent c.w c.h*c.H := by
  have hu := Thin.Grid.up_le (show 1 ≤ c.H+(c.w+1)*c.L from
    h.pos.trans (Nat.le_add_right _ _))
  have hm := Nat.mul_le_mul_left (c.w+1) h.length
  have hl : c.L ≤ (c.w+1)*c.L := Nat.le_mul_of_pos_left c.L (Nat.succ_pos c.w)
  have he : extent c.w c.h*c.H =
      4*(c.H+(c.w+1)*(Sheet.lengthFactor c.w c.h*c.H)) := by unfold extent; ring
  rw [he,radius]
  constructor <;> omega

def localCost (c : Sheet) (n : ℕ) (T A : ℝ) := T+cost c n T A

theorem World.solve_meets (h : World p P d D σ γ f) (I : Span p.length)
    (z : c.Station n) (hf : c.Fits n) (hu : c.Limits n U P)
    (hr : Bounded (core G (p.getVert I.left) (p.getVert I.right)) c.w)
    (hd : Near G (p.getVert I.left) (p.getVert I.right) c.H)
    (hs : Balanced G (p.getVert I.left) (p.getVert I.right) c.w (a,b))
    (he : ((extent c.w c.h*c.H:ℕ):ℝ) ≤ D*I.len) :
    let T := Locality.allowance P.bits P.shots D P.θ (weight d) f I
    let A := Sheet.tariff c.w c.h U P*Real.sqrt (c.H*OnePin.normSq (weight d) (f I))
    Meets (solve z P d G (p.getVert I.left) (p.getVert I.right) a b)
      (Delivered G a b) (localCost c n T A) (P.batchRisk+risk c n P) := by
  intro T A
  have hm : 1 ≤ radius c := hf.pos.trans ((Nat.le_add_right _ _).trans (radius_ge c))
  have hm' := (Nat.cast_le (α := ℝ) |>.mpr (extent_le hf).1).trans he
  have hl : 4*(c.L:ℝ) ≤ D*I.len :=
    le_trans (by exact_mod_cast (extent_le hf).2) he
  have hg := canopy_of_profiles h.profile I h.wide h.pos h.small h.precise h.capacity c.L_ge hl h.room
  have ho := cover_of_profiles h.profile I (radius c) hm'
  obtain ⟨hk,S,hb,hp⟩ := middle (L := c.L) hs hd
  have hδ := Sheet.risk_nonneg (C := dial P d (Fin.last P.clocks)) c h.precise n
  change 0 ≤ c.risk P n at hδ
  rw [solve_eq,localCost]
  refine (h.clock I hm hm').seq (by unfold risk; positivity) ?_
  intro r ht
  have hv : Venue c (dial P d r.1) G (p.getVert I.left) (p.getVert I.right) a b S U T (f I) :=
    ⟨hf,ht,hr,hb,hp,hk,h.fine,hu,hg,ho⟩
  exact hv.print_meets z

end PathPrinting.Blocks.Portal
