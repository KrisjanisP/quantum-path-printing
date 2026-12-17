module

public import PathPrinting.MaskTapes

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin.Grid
open Kruskal Electrical SimpleGraph Paid

/-- Fixed before any graph, pins, measurements or random draws. -/
structure Station (c : Grid) where
  j : ℕ
  l : ℕ
  b : Mask c.n c.q
  sized : c.Fits
  chosen : c.Chosen j l
  layer : Layer b c.r c.ν c.δ c.a

variable {c : Grid}

theorem Fits.station (hc : c.Fits) : Nonempty c.Station := by
  obtain ⟨j,l,h⟩ := hc.pick
  obtain ⟨b,hb⟩ := hc.mask
  exact ⟨j,l,b,hc,h,hb⟩

def radius (c : Grid) := 128*c.L+c.K+(c.L+c.L+c.R+c.H)

theorem Fits.room (hc : c.Fits) : Room c.L c.K c.R c.H c.radius := by
  have hl := hc.pos.trans c.short
  have hk : 0 < c.K := Nat.mul_pos (by unfold up; positivity) hl
  have hh : 0 < c.H := by unfold H up; positivity
  unfold radius
  exact ⟨hl,hk,hh,by omega,by omega,by omega⟩

def calls (c : Grid) := (c.plan c.cap c.cap).calls
def tape (s : c.Station) := s.j*c.q+s.l*c.q

variable [NeZero c.n] {G : SimpleGraph (Fin c.n)} {x y : Fin c.n}
    {C : Dial (Fin c.n)} {A : ℝ}

def Station.run (s : c.Station) (C : Dial (Fin c.n)) (G : SimpleGraph (Fin c.n))
    (x y : Fin c.n) (k : ℕ) :=
  (c.plan s.j s.l).run s.b C G x y k

theorem Station.runs (s : c.Station) (C : Dial (Fin c.n)) (G : SimpleGraph (Fin c.n))
    (x y : Fin c.n) (k : ℕ) :
    Builds (Shot G C.c) (s.run C G x y k) ∧
      Bound (s.run C G x y k) (k*(tape s+c.calls*C.stride)) := by
  obtain ⟨hl,hk,hh⟩ := c.binary s.sized.binary
  exact (c.plan s.j s.l).runs s.b C G x y k s.sized.binary hl hk hh

/-- One tuned clock, no assumptions about random orders. Each
successful attempt produces both endpoints of the balanced block. -/
theorem Station.meets_at {M : ℕ} (s : c.Station) (h : Tuned G x y C.c M C.P C.i A)
    (hm : c.radius ≤ M)
    (hw : Bounded (core G x y) c.w) (hne : x ≠ y) (hn : Near G x y c.J)
    (ht : 5*C.P.θ < 1/24) (hv : ((c.w:ℝ)+1)*(400*c.L*C.P.θ) ≤ G.dist x y)
    (he : c.Accurate C.P.η) (k : ℕ) :
    Meets (s.run C G x y k) (fun z => ∃ ab, z = some ab ∧ Balanced G x y c.w ab)
      (k*((tape s:ℝ)+c.calls*A)) (k*c.hazard C.P.η+(1/2:ℝ)^k) := by
  have hr := s.sized.room
  have room : Room c.L c.K c.R c.H M :=
    ⟨hr.pos,hr.second,hr.probe,hr.initial.trans hm,hr.check.trans hm,hr.zone.trans hm⟩
  have hc : ((c.plan s.j s.l).roll s.b).Setup C G x y M c.R A :=
    ⟨h,hw,hne,hn,s.sized.pos,c.short,room,ht,hv⟩
  rw [tape,Nat.cast_add]
  exact (s.chosen.sized.amplify s.layer hc k (s.chosen.loss he)).weaken
    (fun _ hz => hz) le_rfl (add_le_add
      (mul_le_mul_of_nonneg_left (s.chosen.error _) (Nat.cast_nonneg _)) le_rfl)

theorem Station.meets (s : c.Station) (h : Tuned G x y C.c c.radius C.P C.i A)
    (hw : Bounded (core G x y) c.w) (hne : x ≠ y) (hn : Near G x y c.J)
    (ht : 5*C.P.θ < 1/24) (hv : ((c.w:ℝ)+1)*(400*c.L*C.P.θ) ≤ G.dist x y)
    (he : c.Accurate C.P.η) (k : ℕ) :
    Meets (s.run C G x y k) (fun z => ∃ ab, z = some ab ∧ Balanced G x y c.w ab)
      (k*((tape s:ℝ)+c.calls*A)) (k*c.hazard C.P.η+(1/2:ℝ)^k) :=
  s.meets_at h le_rfl hw hne hn ht hv he k

end PathPrinting.Blocks.Thin.Grid
