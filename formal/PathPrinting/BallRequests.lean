module

public import PathPrinting.GroverApply
public import PathPrinting.BallReadRows
public import PathPrinting.NeighborSurvey

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Schedule Physical
open scoped GraphFlow

variable {V U : Type} [Fintype V] {c : V → ℕ} {w : ℕ}

/-- Instructions for a fixed graph and one bank of raw XOR routes.
Readings are single shots; a search reserves its full retry ticket. -/
inductive Sensor (P : Settings) (G : SimpleGraph V) (R : Routes V U c w)
    (O : U → Word w) (r : ℕ) : (X : Type) → PMF X → ℕ → Type where
  | bit (D : SimpleGraph V) (hd : D = G ∨ ∃ Z, D = eraseSet G Z)
      (x y : V) (H : ℕ) (i : Index P.clocks) :
    Sensor P G R O r Bool (P.coin D c x y H i).toPMF (steps (tick i.1) P.bits)
  | edge (x y : V) (H : ℕ) (l : Fin (P.clocks+1)) :
    Sensor P G R O r (Option G.edgeSet)
      ((pair G c x y H).edgeDraw (tick l) P.bits (tick_ge _) H) (steps (tick l) P.bits)
  | search (v : V) (f : V → Bool) :
    Sensor P G R O r (Option V) (Grover.forget ((R v).execute O r f))
      (Grover.ticket (c v) r)

def Settings.allowed (P : Settings) (G : SimpleGraph V) (R : Routes V U c w)
    (O : U → Word w) (r : ℕ) : Pricing :=
  fun X μ k => Nonempty (Sensor P G R O r X μ k)

namespace Settings
variable {R : Routes V U c w} {O : U → Word w} {B : Bank V c} (P : Settings)
  (G : SimpleGraph V) (r : ℕ)

theorem locate_builds (h : Routes.Supplies R O B) (v : V) (f : V → Bool) :
    Builds (P.allowed G R O r) (locate B r v f) := by
  rw [← Grover.Router.locate_eq (h v)]
  exact Builds.ask (P := P.allowed G R O r) ⟨Sensor.search v f⟩

theorem read_builds (R : Routes V U c w) (O : U → Word w) (x y : V) (H : ℕ) :
    Builds (P.allowed G R O r) (P.calibrate G c x y H) :=
  P.calibrate_builds G c x y H fun i => ⟨Sensor.bit G (.inl rfl) x y H i⟩

theorem order_builds (R : Routes V U c w) (O : U → Word w) (x y : V) :
    Builds (P.allowed G R O r) (P.order G c x y) :=
  (Builds.seek (fun j => (P.read_builds G r R O x y (2^j)).send Prod.snd)
    (P.levels+1) 0).send _

end Settings
end PathPrinting.Balls
