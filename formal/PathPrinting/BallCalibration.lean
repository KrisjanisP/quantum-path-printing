module

public import PathPrinting.BallPair

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Locality SimpleGraph GraphFlow Slots Schedule Confidence Forest Paid MeasureTheory
open scoped GraphFlow

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t x y : V} {p : G.Walk s t}
  {b A H : ℕ} {α : ℝ} {c : V → ℕ} {P : Settings}
  {f : Span p.length → V → ℝ} {I : Span p.length}

namespace Settings

abbrev Reading (P : Settings) := Fin (P.clocks+1) × ℝ

def report (P : Settings) (e : Index P.clocks → ℝ) : Reading P × ℕ :=
  let i := (first e (P.θ/2)).getD (Fin.last P.clocks)
  ((i,e (i,true)),work P.bits 1 P.shots i)

theorem report_local (P : Settings) (e e' : Index P.clocks → ℝ)
    {i : Fin (P.clocks+1)} (hi : first e (P.θ/2) = some i)
    (h : ∀ j ≤ i, e' (j,false) = e (j,false)) (hm : e' (i,true) = e (i,true)) :
    P.report e' = P.report e := by
  simp only [report,first_local _ _ _ i hi h,hi,Option.getD_some,hm]

/-- Finite trial table coupling. The reported work is for the plus
prefix and the single selected minus row. -/
def calibrate (P : Settings) (G : SimpleGraph V) (c : V → ℕ) (x y : V) (H : ℕ) :
    Paid P.Reading :=
  let L := pair G c x y H
  finiteLaw (batch (L.probeP P.clocks P.bits H) (L.probeP_mem _ _ _))
    (measurable_takeSlots P.shots) fun a => P.report (estimate P.shots (padSlots false a))

def Calibrated (P : Settings) (G : SimpleGraph V) (c : V → ℕ) (x y : V) (H : ℕ)
    (T : ℝ) (r : P.Reading) :=
  ‖(pair G c x y H).twoState H (tick r.1) 1‖^2 ≤ P.θ ∧
  Accurate G x y H (2*P.θ) r.2 ∧
  (P.shots:ℝ)*steps (tick r.1) P.bits ≤ T

def fee (P : Settings) (b : ℕ) (α : ℝ) (c : V → ℕ) {d : ℕ} (f : Span d → V → ℝ) :=
  allowance P.bits P.shots (P.radius b α) P.θ (weight c) f

def cap (P : Settings) (b : ℕ) (α : ℝ) (G : SimpleGraph V) (s : V)
    (c : V → ℕ) (d : ℕ) :=
  4*P.radius b α/P.θ * (d*OnePin.mass (cut G s (weight c))) ≤
    (Calibration.clock P.clocks)^2

theorem radius_one (P : Settings) (b : ℕ) (α : ℝ) : 1 ≤ P.radius b α := by
  have := P.pos
  unfold radius
  exact le_add_of_nonneg_left (by positivity)

theorem fee_nonneg (P : Settings) (b : ℕ) (α : ℝ) (c : V → ℕ)
    {d : ℕ} (f : Span d → V → ℝ) (I : Span d) : 0 ≤ P.fee b α c f I := by
  unfold fee allowance rate
  positivity

theorem Ready.calibrate (h : P.Ready b A α) (hc : Capacity G c)
    (hp : Profiles p (P.radius b α) (P.θ/4) P.γ f) (hcap : P.cap b α G s c p.length)
    (hh : 1 ≤ H) (hu : (H:ℝ) ≤ P.radius b α * I.len)
    (hx : ClockReuse.Ball G (p.getVert I.left) x (P.radius b α*I.len))
    (hy : ClockReuse.Ball G (p.getVert I.left) y (P.radius b α*I.len)) :
    Meets (P.calibrate G c x y H) (P.Calibrated G c x y H (P.fee b α c f I))
      (P.fee b α c f I) P.batchRisk := by
  let L := pair G c x y H
  have hpos : (0:ℝ) < H := by exact_mod_cast hh
  have hpins (u : Bool) :
      ClockReuse.Ball G (p.getVert I.left) (L.pin u) (P.radius b α*I.len) := by
    cases u
    · exact hy
    · exact hx
  have hr := hp.probe_failure I L le_rfl P.clocks P.bits P.shots (weight c) H P.θ P.η
    (P.radius_one _ _) (by linarith [h.positive]) (by linarith) (by linarith [h.upper])
    hpos hu hc.one (hc.valid le_rfl _ _ hh) (Search.net_ok G) hpins hcap
    h.prec h.count h.error h.log
  unfold Meets Confidence.miss Settings.calibrate
  rw [finiteLaw_event]
  apply (measureReal_mono ?_).trans hr
  intro ω hbad hgood
  apply hbad
  simp only [estimate_pad]
  let e := estimate P.shots ω
  obtain ⟨⟨i,hi,hplus,hF,hd,_⟩,ht⟩ := hgood
  have hw : (work P.bits 1 P.shots i : ℝ) ≤ P.fee b α c f I := ht i hi
  have hstep : (P.shots:ℝ)*steps (tick i) P.bits ≤ P.fee b α c f I := by
    refine le_trans ?_ hw
    exact_mod_cast (show P.shots*steps (tick i) P.bits ≤ work P.bits 1 P.shots i by
      simp only [work,one_mul]
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have ha : Accurate G x y H (2*P.θ) (e (i,true)) := by
    refine ⟨?_,hd⟩
    intro r hr
    by_cases hxy : G.Reachable x y
    · obtain ⟨w,hw,_⟩ := hxy.exists_path_of_dist
      obtain ⟨F,hflow,_⟩ := exists_electric_le_path G L.G (Search.net_ok G) w hw
      have he := electric_resistance L.G (Search.net_ok G) hr.2.1.distinct hflow
      have hR : r = Flow.energy F := le_antisymm (he.2.2 _ hr.2.1) (hr.2.2 _ he.2.1)
      rw [hR]
      exact hF F hflow
    · exact (not_lt_of_ge (hr.2.2 _ (resistanceGE_unreachable hxy
        (by linarith [hr.1] : 0 < r+1))) (by linarith)).elim
  simp only [report,hi,Option.getD_some]
  exact ⟨⟨by rw [tick_cast]; exact hplus,ha,hstep⟩,hw⟩

end Settings
end PathPrinting.Balls
