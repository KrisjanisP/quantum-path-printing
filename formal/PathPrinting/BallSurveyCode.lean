module

public import PathPrinting.BallRequests
public import PathPrinting.BallScreenCode

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Settings
open Schedule Physical Confidence
open scoped GraphFlow

variable {V U : Type} [Fintype V] {c : V → ℕ} {w : ℕ}
  {R : Routes V U c w} {O : U → Word w} {B : Bank V c}
  (P : Settings) (G : SimpleGraph V) (r : ℕ)

theorem shared_builds (R : Routes V U c w) (O : U → Word w)
    (H : ℕ) (l : Fin (P.clocks+1)) (D : SimpleGraph V)
    (hd : D = G ∨ ∃ Z, D = eraseSet G Z) (x y : V) :
    Builds (P.allowed G R O r) (P.shared c H l D x y) := by
  have he := Builds.mean (P := P.allowed G R O r) (P.coin D c x y H (l,true))
    (w := steps (tick l) P.bits) ⟨Sensor.bit D hd x y H (l,true)⟩ P.shots
  simp only [shared,Slots.Layout.estimateAt,Paid.send,chargedRow,PMF.map_comp,
    Function.comp_def]
  simp only [ticket,PMF.map_comp,Function.comp_def] at he
  exact he

local instance {E : Type} : MeasurableSpace (Option E) := ⊤

theorem probeSlots_builds [LinearOrder V] (h : Routes.Supplies R O B)
    (b A : ℕ) (x y : V) (H : ℕ) (l : Fin (P.clocks+1)) :
    Builds (P.allowed G R O r) (P.probeSlots B r G b A x y H l) := by
  apply Builds.surveySlots (P.locate_builds G r h) G (P.shared_builds G r R O H l)
  apply Builds.row
  rw [PMF.toMeasure_toPMF]
  exact ⟨Sensor.edge x y H l⟩

end PathPrinting.Balls.Settings
