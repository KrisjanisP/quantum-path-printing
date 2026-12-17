module

public import PathPrinting.BallSurveyCode
public import PathPrinting.BallGridCode

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Settings
open Physical

variable {V U : Type} [Fintype V] [LinearOrder V] {c : V → ℕ} {w : ℕ}
  {R : Routes V U c w} {O : U → Word w} {B : Bank V c}
  (P : Settings) (G : SimpleGraph V) (r : ℕ)

theorem serveSlots_builds (h : Routes.Supplies R O B) (b A : ℕ) (x y : V) :
    Builds (P.allowed G R O r) (P.serveSlots B r G b A x y) :=
  (P.order_builds G r R O x y).seq fun H =>
    (P.read_builds G r R O x y (16*H)).seq fun q =>
      P.probeSlots_builds G r h b A x y H q.1

theorem askSlots_builds (h : Routes.Supplies R O B) (b A : ℕ) (α : ℝ)
    (X Y : Finset V) :
    Builds (P.allowed G R O r) (P.askSlots B r G b A α X Y) :=
  Builds.nodeSlots Builds.collect (P.locate_builds G r h)
    (P.serveSlots_builds G r h b A) b A α X Y

end PathPrinting.Balls.Settings
