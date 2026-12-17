module

public import PathPrinting.OuterMenu

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Kruskal Electrical SimpleGraph Locality Balls Paid Inspection Portal Thin.Grid

/-- Numerical conditions chosen before the graph. The public calls,
voltage factor and inspection tolerances are independent of the tag. -/
structure Rules (n w b U : ℕ) (D : ℝ) (P : Settings) : Prop where
  pins : n ≤ 2^b
  rank : w+1 ≤ 2^b
  scale : 32*(w+1)*n ≤ 2^b
  scan : 4 ≤ D
  room : ((reach n w b*(32*(w+1)):ℕ):ℝ) ≤ D
  spread : (Portal.spread w (bits b):ℝ) ≤ D
  voltage : 12800*((w:ℝ)+1)^2*(grid n w 1 b).factor*P.θ ≤ 1
  error : (grid n w 1 b).calls*P.η ≤ 1/(2:ℝ)^(20*bits b)
  limits : (Sheet.publicSheet w 1 b).Limits n U P

def trialPrice (n w b : ℕ) (P : Settings) (D : ℝ) :=
  let T := unitPrice P D
  T+(bits b:ℝ)*((bitsBound w (bits b):ℝ)+(grid n w 1 b).calls*T)

def trialRisk (b : ℕ) (P : Settings) := P.batchRisk+2/(2:ℝ)^(bits b)

theorem trial_nonneg {P : Settings} (hp : Precision P) (b : ℕ) : 0 ≤ trialRisk b P := by
  have := batch_nonneg hp
  unfold trialRisk
  positivity

variable {n w b U : ℕ} {D : ℝ} {P : Settings}
    {G : SimpleGraph (Fin n)} {x y : Fin n} {d : Fin n → ℕ}

theorem Rules.radius (r : Rules n w b U D P) (e : Tag b) {l : ℕ}
    (hh : height e ≤ 32*(w+1)*l) :
    ((reach n w b*height e:ℕ):ℝ) ≤ D*l := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right r.room (Nat.cast_nonneg l))
  exact_mod_cast (show reach n w b*height e ≤ reach n w b*(32*(w+1))*l by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ hh)

theorem Rules.fit (r : Rules n w b U D P) (e : Tag b) : (page w b e).Fits n :=
  Sheet.fit r.pins r.rank (height_le e) ⟨_,rfl⟩

private theorem measured {c : Thin.Grid} [NeZero c.n] (z : c.Station)
    {C : Dial (Fin c.n)} {F : SimpleGraph (Fin c.n)} {u v : Fin c.n} {A : ℝ} {M k : ℕ}
    (hh : 8 ≤ k) (hn : c.n ≤ 2^k) (hr : c.w+1 ≤ 2^k) (hl : 2*c.cap ≤ 2^k)
    (hk : c.T = 32*k) (hη : c.calls*C.P.η ≤ 1/(2:ℝ)^(20*k))
    (h : Tuned F u v C.c M C.P C.i A) (hm : c.radius ≤ M)
    (hw : Bounded (core F u v) c.w) (hne : u ≠ v) (hd : Near F u v c.J)
    (hu : c.J ≤ 32*(c.w+1)*F.dist u v) (hf : 5*C.P.θ < 1/24)
    (hv : 12800*((c.w:ℝ)+1)^2*c.factor*C.P.θ ≤ 1) :
    Meets (z.run C F u v k) (fun z => ∃ ab, z = some ab ∧ Balanced F u v c.w ab)
      ((k:ℝ)*((tape z:ℝ)+c.calls*A)) (2/(2:ℝ)^k) := by
  obtain ⟨he,hz⟩ := accurate_of_le hh hn hr hl hk C.P.η hη
  have hv' := Thin.Grid.voltage (c := c) h.precision.pos.le hu hv
  exact (z.meets_at h hm hw hne hd hf hv' he k).weaken
    (fun _ z => z) le_rfl ((add_le_add (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _))
      le_rfl).trans (amplified (by omega)))

variable [NeZero n]

theorem Rules.boundaries (r : Rules n w b U D P) (z : Menu n w b) (e : Tag b)
    {i : Fin (P.clocks+1)} {A : ℝ}
    (ht : Tuned G x y d (reach n w b*height e) P i A)
    (hw : Bounded (core G x y) w) (hne : x ≠ y) (hd : Near G x y (height e))
    (hl : height e ≤ 32*(w+1)*G.dist x y) (hf : 5*P.θ < 1/24) :
    Meets ((z.boundary e).run (dial P d i) G x y (bits b))
      (fun z => ∃ ab, z = some ab ∧ Balanced G x y w ab)
      ((bits b:ℝ)*((tape (z.boundary e):ℝ)+(grid n w 1 b).calls*A)) (2/(2:ℝ)^(bits b)) := by
  have hh : 8 ≤ bits b := by unfold bits; omega
  have hm := reach_le n w b (height e) (Nat.one_le_pow _ _ (by decide))
  exact measured (z.boundary e) (C := dial P d i) (F := G) (u := x) (v := y)
    hh (grid_input r.pins) (grid_input r.rank)
    ((Nat.mul_le_mul_right _ (by decide : 2 ≤ 64)).trans (grid_size r.rank n (height e)))
    rfl r.error ht hm hw hne hd hl hf r.voltage

end PathPrinting.Blocks.Outer
