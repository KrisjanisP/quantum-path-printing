module

public import PathPrinting.PortalRoom
public import PathPrinting.PortalReach

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open Kruskal Electrical SimpleGraph Locality Balls Paid Inspection

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
    {D σ γ : ℝ} {f : Span p.length → V → ℝ} {P : Settings} {d : V → ℕ}

/-- Common to all subintervals of one reference path. Neither the
path nor the profiles are data of the subroutines. -/
structure World (p : G.Walk s t) (P : Settings) (d : V → ℕ) (D σ γ : ℝ)
    (f : Span p.length → V → ℝ) : Prop where
  shortest : p.length = G.dist s t
  profile : Profiles p D σ γ f
  precise : Precision P
  capacity : Capacity G d
  wide : 1 ≤ D
  pos : 0 < σ
  small : 16*σ ≤ P.θ
  fine : 5*P.θ < 1/24
  room : 4*D/P.θ * (p.length*OnePin.mass (Slots.cut G s (weight d))) ≤
    (Calibration.clock P.clocks)^2

def loadAt {l : ℕ} (d : V → ℕ) (f : Span l → V → ℝ) (I : Span l) :=
  Real.sqrt (I.len*OnePin.normSq (weight d) (f I))

namespace World
variable (h : World p P d D σ γ f) (I : Span p.length)
include h

theorem load_ge : 1 ≤ loadAt d f I := by
  have hl : (1:ℝ) ≤ I.len := by exact_mod_cast I.pos
  have hm := (h.profile.mass_bounds h.wide I _ h.capacity.one).1
  simpa only [loadAt,Real.sqrt_one] using Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hl hm)

theorem length :
    G.dist (p.getVert I.left) (p.getVert I.right) = I.len := by
  obtain ⟨q,hq,hl⟩ := GraphFlow.segment_exists p I.lt.le I.bound
  exact (length_eq_dist_of_subwalk h.shortest hq).symm.trans hl

theorem left : ClockReuse.Ball G (p.getVert I.left) (p.getVert I.left) (D*I.len) :=
  ⟨.nil,by simp,by have := h.wide; simp only [Walk.length_nil,Nat.cast_zero]; positivity⟩

theorem right : ClockReuse.Ball G (p.getVert I.left) (p.getVert I.right) (D*I.len) := by
  obtain ⟨q,hq,hl⟩ := GraphFlow.segment_exists p I.lt.le I.bound
  refine ⟨q,q.isPath_of_length_eq_dist (length_eq_dist_of_subwalk h.shortest hq),?_⟩
  rw [hl]
  exact le_mul_of_one_le_left (Nat.cast_nonneg I.len) h.wide

theorem clock {M : ℕ} (hm : 1 ≤ M) (hu : (M:ℝ) ≤ D*I.len) :
    Meets (P.calibrate G d (p.getVert I.left) (p.getVert I.right) M)
      (fun z => Tuned G (p.getVert I.left) (p.getVert I.right) d M P z.1
        (Locality.allowance P.bits P.shots D P.θ (weight d) f I))
      (Locality.allowance P.bits P.shots D P.θ (weight d) f I) P.batchRisk :=
  tune h.precise h.capacity h.profile I h.wide h.pos (by linarith [h.pos,h.small]) hm hu
    (h.left I) (h.right I) h.room

end World
end PathPrinting.Blocks.Portal
