module

public import PathPrinting.BallObservation
public import PathPrinting.BallRequests

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open scoped GraphFlow

variable {V U : Type} [Fintype V] {P : Settings} {G : SimpleGraph V}
  {c : V → ℕ} {w : ℕ} {R : Routes V U c w}
  {O : U → Physical.Word w} {r : ℕ}

def Sensor.measure {X : Type} {p : PMF X} {k : ℕ} :
    Sensor P G R O r X p k → PMF (X × ℕ × ℕ)
  | .bit D _ x y H i =>
      (P.coin D c x y H i).toPMF.map (fun a => (a, Schedule.steps (Schedule.tick i.1) P.bits, 0))
  | .edge x y H l =>
      ((pair G c x y H).edgeDraw (Schedule.tick l) P.bits (Schedule.tick_ge _) H).map
        (fun a => (a, Schedule.steps (Schedule.tick l) P.bits, 0))
  | .search v f => ((R v).execute O r f).map (fun z => (z.1,0,z.2))

theorem Sensor.measure_law {X : Type} {p : PMF X} {k : ℕ}
    (s : Sensor P G R O r X p k) : s.measure.map Prod.fst = p := by
  cases s <;> simp [measure, PMF.map_comp, Function.comp_def, Grover.forget]
    <;> exact PMF.map_id _

theorem Sensor.measure_bound {X : Type} {p : PMF X} {k : ℕ}
    (s : Sensor P G R O r X p k) :
    ∀ z ∈ s.measure.support, z.2.1 + z.2.2 ≤ k := by
  cases s with
  | bit D hd x y H i =>
    intro z hz
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    simp
  | edge x y H l =>
    intro z hz
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    simp
  | search v f =>
    intro z hz
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    simpa using (R v).execute_bound O r f a ha

def Settings.meter (P : Settings) (G : SimpleGraph V) (R : Routes V U c w)
    (O : U → Physical.Word w) (r : ℕ) : Observer (P.allowed G R O r) where
  read ok := (Classical.choice ok).measure
  law ok := (Classical.choice ok).measure_law
  bound ok := (Classical.choice ok).measure_bound

end PathPrinting.Balls
