module

public import PathPrinting.InspectStream
public import PathPrinting.InspectSpace
public import PathPrinting.KruskalTariff
public import PathPrinting.KruskalFuel

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open SimpleGraph Kruskal Electrical Balls Paid Schedule Confidence
variable {V : Type} [Fintype V] {D E G : SimpleGraph V} {c : V → ℕ}
    {P : Settings} {H : ℕ}

def ceiling (P : Settings) : ℕ :=
  P.shots*(2*(2+1)*(P.bits+2)*tick P.clocks)

theorem report_bound (P : Settings) (e : Index P.clocks → ℝ) :
    (P.report e).2 ≤ ceiling P := by
  let i := (P.report e).1.1
  change work P.bits 1 P.shots i ≤ _
  refine (work_le _ _ _ _ le_rfl).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
  exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt))

theorem calibration_bound (P : Settings) (D : SimpleGraph V) (c : V → ℕ) (u v : V) (H : ℕ) :
    Bound (P.calibrate D c u v H) (ceiling P) := by
  intro z hz
  obtain ⟨ω,rfl⟩ := finiteLaw_support _ (measurable_takeSlots P.shots) _ hz
  exact report_bound P _

variable [DecidableEq V]

/-- Every call recalibrates on the subgraph being tested. The
profile used to analyse a piece is never supplied to this test. -/
def measure (P : Settings) (c : V → ℕ) (H : ℕ) (D : SimpleGraph V) (u v : V) : Paid Bool :=
  if u = v then ret true else (P.calibrate D c u v H).send (fun z => decide (5/12 < z.2))

theorem measure_runs (P : Settings) (c : V → ℕ) (hd : D ≤ G) (hh : BinaryHeight H)
    (u v : V) : Builds (Shot G c) (measure P c H D u v) ∧
      Bound (measure P c H D u v) (ceiling P) := by
  unfold measure
  split
  · exact ⟨Builds.ret _ _,ret_bound _ _⟩
  obtain ⟨q,rfl⟩ := hh
  exact ⟨(P.calibrate_builds D c u v _ (Shot.probe P D hd u v q)).send _,
    (calibration_bound P D c u v _).send _⟩

structure Chart (V : Type) where
  key : Sym2 V → ℕ
  cut : ℕ → ℕ
  budget : ℕ
  d : ℕ
  decode : ℕ → V × V
  size : ℕ → ℕ

namespace Chart
variable {z : Chart V}

def read (z : Chart V) (P : Settings) (c : V → ℕ) (E : SimpleGraph V) (j : ℕ)
    (u v : V) (k : ℕ) := measure P c (z.size j) (below E z.key k) u v

/-- `E` is retained; `D` still contains every edge except those
explicitly peeled off by the table. -/
def gauge (z : Chart V) (P : Settings) (c : V → ℕ) (D E : SimpleGraph V) : Gauge V where
  key := z.key
  cut := z.cut
  budget := z.budget
  step j := pivot z.d z.decode (z.read P c E j)
  test j u v e := measure P c (4*z.size j) (D.deleteEdges {e}) u v

def cap (z : Chart V) (P : Settings) := (z.d+1)*ceiling P

theorem step_runs (P : Settings) (c : V → ℕ) (D : SimpleGraph V) (he : E ≤ G)
    (hh : ∀ j, BinaryHeight (z.size j)) (j : ℕ) (u v : V) :
    Builds (Shot G c) ((z.gauge P c D E).step j u v) ∧
      Bound ((z.gauge P c D E).step j u v) (z.cap P) := by
  have hr (a b : V) (k : ℕ) := measure_runs P c ((below_le E z.key k).trans he) (hh j) a b
  exact ⟨pivot_builds (read := z.read P c E j) (fun a b k => (hr a b k).1) _ _ _ _,
    pivot_bound (read := z.read P c E j) (fun a b k => (hr a b k).2) _ _ _ _⟩

theorem scan_runs (P : Settings) (c : V → ℕ) (hd : D ≤ G) (he : E ≤ D)
    (hh : ∀ j, BinaryHeight (z.size j)) (n : ℕ) (a b : V) :
    Builds (Shot G c) ((z.gauge P c D E).scan n a b) ∧
      Bound ((z.gauge P c D E).scan n a b) (Gauge.hard z.budget (z.cap P) n) := by
  refine Gauge.scan_runs (step_runs P c D (he.trans hd) hh) ?_ n a b
  intro j u v e
  have h4 : BinaryHeight (4*z.size j) := (hh j).scale 2
  obtain ⟨hb,hk⟩ := measure_runs P c ((D.deleteEdges_le {e}).trans hd) h4 u v
  exact ⟨hb,hk.weaken (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩

end Chart
end PathPrinting.Blocks.Inspection
