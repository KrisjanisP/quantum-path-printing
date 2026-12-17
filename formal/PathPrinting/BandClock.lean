module

public import PathPrinting.BallStep
public import PathPrinting.BandChoice

@[expose] public section
noncomputable section
namespace PathPrinting
open SimpleGraph GraphFlow Flow Confidence Schedule Balls Paid Forest
open scoped GraphFlow

theorem Paid.Meets.reply {A : Type} {p : Paid A} {P : A → Prop} {t δ : ℝ}
    (h : Meets p P t δ) : miss (p.map Prod.fst) P ≤ δ := by
  rw [miss,PMF.toOuterMeasure_map_apply]
  exact (miss_mono (p := p) (ok := fun y => P y.1 ∧ (y.2:ℝ) ≤ t)
    (good := fun y => P y.1) (fun _ hy => hy.1)).trans h

namespace Electrical

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y u v : V}
  {c : V → ℕ} {P : Settings} {i : Fin (P.clocks+1)} {L H : ℕ} {T : ℝ}

/-- Use the same probe parameters as the finite sampling layer, but
without a ball-deletion promise or its threshold and radius choices. -/
structure Precision (P : Settings) : Prop where
  pos : 0 < P.θ
  small : P.θ ≤ 1/100
  bits : 2/(2:ℝ)^P.bits ≤ P.θ/8
  count : 0 < P.shots
  risk : 0 < P.η
  log : Real.log (2/P.η) ≤ 2*(P.shots:ℝ)*(P.θ/8)^2

structure Tuned (G : SimpleGraph V) (x y : V) (c : V → ℕ) (L : ℕ) (P : Settings)
    (i : Fin (P.clocks+1)) (T : ℝ) : Prop where
  precision : Precision P
  capacity : Capacity G c
  scale : 1 ≤ L
  plus : ‖(pair G c x y L).twoState L (tick i) 1‖^2 ≤ P.θ
  work : (P.shots:ℝ)*steps (tick i) P.bits ≤ T

theorem tune_report {s t : V} {p : G.Walk s t} {U σ γ : ℝ} {f : Locality.Span p.length → V → ℝ}
    (h : Precision P) (hc : Capacity G c) (hp : Locality.Profiles p U σ γ f)
    (I : Locality.Span p.length) (hU : 1 ≤ U) (hs : 0 < σ) (ht : 4*σ ≤ P.θ)
    (hl : 1 ≤ L) (hu : (L:ℝ) ≤ U*I.len)
    (hx : ClockReuse.Ball G (p.getVert I.left) x (U*I.len))
    (hy : ClockReuse.Ball G (p.getVert I.left) y (U*I.len))
    (hcap : 4*U/P.θ * (p.length*OnePin.mass (Slots.cut G s (weight c))) ≤
      (Calibration.clock P.clocks)^2) :
    let M := Locality.allowance P.bits P.shots U P.θ (weight c) f I
    Meets (P.calibrate G c x y L)
      (fun r => Tuned G x y c L P r.1 M ∧ Accurate G x y L (2*P.θ) r.2) M P.batchRisk := by
  intro M
  let A := pair G c x y L
  have hpins (b : Bool) : ClockReuse.Ball G (p.getVert I.left) (A.pin b) (U*I.len) := by
    cases b
    · exact hy
    · exact hx
  have hr := hp.probe_failure I A le_rfl P.clocks P.bits P.shots (weight c) L P.θ P.η
    hU hs ht (by linarith [h.small]) (by exact_mod_cast hl) hu hc.one
    (hc.valid le_rfl _ _ hl) (Search.net_ok G) hpins hcap h.bits h.count h.risk h.log
  unfold Meets miss Settings.calibrate
  rw [finiteLaw_event]
  apply (MeasureTheory.measureReal_mono ?_).trans hr
  intro ω hbad hgood
  apply hbad
  simp only [estimate_pad]
  let e := estimate P.shots ω
  obtain ⟨⟨j,hj,hplus,hF,hd,_⟩,htime⟩ := hgood
  have hw : (work P.bits 1 P.shots j : ℝ) ≤ M := htime j hj
  have ha : Accurate G x y L (2*P.θ) (e (j,true)) := by
    refine ⟨?_,hd⟩
    intro r hr
    by_cases hxy : G.Reachable x y
    · obtain ⟨w,hw,_⟩ := hxy.exists_path_of_dist
      obtain ⟨F,hflow,_⟩ := exists_electric_le_path G A.G (Search.net_ok G) w hw
      have he := electric_resistance A.G (Search.net_ok G) hr.2.1.distinct hflow
      have hR : r = Flow.energy F := le_antisymm (he.2.2 _ hr.2.1) (hr.2.2 _ he.2.1)
      rw [hR]
      exact hF F hflow
    · exact (not_lt_of_ge (hr.2.2 _ (resistanceGE_unreachable hxy
        (by linarith [hr.1] : 0 < r+1))) (by linarith)).elim
  simp only [Settings.report,hj,Option.getD_some]
  refine ⟨⟨⟨h,hc,hl,by rw [tick_cast]; exact hplus,?_⟩,ha⟩,hw⟩
  refine le_trans ?_ hw
  exact_mod_cast (show P.shots*steps (tick j) P.bits ≤ work P.bits 1 P.shots j by
    simp only [work,one_mul]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

theorem tune {s t : V} {p : G.Walk s t} {U σ γ : ℝ} {f : Locality.Span p.length → V → ℝ}
    (h : Precision P) (hc : Capacity G c) (hp : Locality.Profiles p U σ γ f)
    (I : Locality.Span p.length) (hU : 1 ≤ U) (hs : 0 < σ) (ht : 4*σ ≤ P.θ)
    (hl : 1 ≤ L) (hu : (L:ℝ) ≤ U*I.len)
    (hx : ClockReuse.Ball G (p.getVert I.left) x (U*I.len))
    (hy : ClockReuse.Ball G (p.getVert I.left) y (U*I.len))
    (hcap : 4*U/P.θ * (p.length*OnePin.mass (Slots.cut G s (weight c))) ≤
      (Calibration.clock P.clocks)^2) :
    let M := Locality.allowance P.bits P.shots U P.θ (weight c) f I
    Meets (P.calibrate G c x y L) (fun r => Tuned G x y c L P r.1 M) M P.batchRisk := by
  exact (tune_report h hc hp I hU hs ht hl hu hx hy hcap).weaken
    (fun _ hr => hr.1) le_rfl le_rfl

namespace Tuned

variable (h : Tuned G x y c L P i T)
include h

theorem nonneg : 0 ≤ T := le_trans (by positivity) h.work

theorem reuse (hd : D ≤ G) (hh : 1 ≤ H) (hl : H ≤ L)
    (hu : ClockReuse.Ball G x u L) (hv : ClockReuse.Ball G x v L) :
    ‖(pair D c u v H).twoState H (tick i) 1‖^2 ≤ 4*P.θ :=
  (pair G c x y L).twoState_reuse (pair D c u v H) (weight c) L (tick i) P.θ H
    (by exact_mod_cast h.scale) (by exact_mod_cast tick_ge _) (weight_nonneg _)
    h.precision.small (h.capacity.valid le_rfl _ _ h.scale) (h.capacity.valid hd _ _ hh)
    (Search.net_ok G) (Search.net_ok D) h.plus hd (by exact_mod_cast hh)
    (by exact_mod_cast hl) hu hv

theorem read (hd : D ≤ G) (hh : 1 ≤ H) (hl : H ≤ L)
    (hu : ClockReuse.Ball G x u L) (hv : ClockReuse.Ball G x v L) :
    Meets (P.shared c H i D u v) (Accurate D u v H (5*P.θ)) T P.η := by
  have hP := h.precision
  have hm := (pair D c u v H).estimateAt_spec i P.bits P.shots (Search.net_ok D)
    (h.capacity.valid hd _ _ hh) (weight_nonneg _) (by exact_mod_cast hh)
    hP.pos hP.bits hP.count hP.risk hP.log
  exact hm.weaken (fun _ ha => ha (h.reuse hd hh hl hu hv)) h.work le_rfl

theorem draw (hd : D ≤ G) (hh : 1 ≤ H) (hl : H ≤ L)
    (hu : ClockReuse.Ball G x u L) (hv : ClockReuse.Ball G x v L) :
    2*‖(pair D c u v H).twoState H (tick i) 1‖ + 2/(2:ℝ)^P.bits ≤
      4*Real.sqrt P.θ + P.θ/8 := by
  have ht := h.reuse hd hh hl hu hv
  have he : ‖(pair D c u v H).twoState H (tick i) 1‖ ≤ 2*Real.sqrt P.θ := by
    nlinarith [Real.sq_sqrt h.precision.pos.le, Real.sqrt_nonneg P.θ]
  linarith [h.precision.bits]

end Tuned
end Electrical
end PathPrinting
