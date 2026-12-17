module

public import PathPrinting.ShotBounds
public import PathPrinting.FrameDepth

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Ten

def box (R : Rules) (n : ℕ) : Bounds := ⟨size n,frameFactor R * size n⟩

def Kit.InRange (A : Kit) (b : Bounds) :=
  max A.P.levels (10+A.b.K+A.P.exponent) ≤ 5*b.N

variable {V : Type} {A : Kit} {b : Bounds}

theorem Kit.InRange.dial (h : A.InRange b) (c : V → ℕ) (z : A.Setting) (hz : z.1 ≤ A.b.K) :
    4+(A.dial c z.1 z.2).K+(A.dial c z.1 z.2).g ≤ 5*b.N ∧ 4+(A.batch z.1).K ≤ 5*b.N := by
  have hq := (le_max_right _ _).trans h
  simp only [Kit.dial,Kit.batch]
  omega

theorem Kit.InRange.prepare [Fintype V] (h : A.InRange b) (hr : b.Room A.P)
    (G : SimpleGraph V) (c : V → ℕ) (x y : V) :
    Builds (Fare G c b) (A.prepare G c x y) :=
  A.prepare_with G c x y fun _ hq => Fare.calibrate hr G c x y (hq.trans h)

namespace Ten.Public
variable {R : Rules} {g n : ℕ} {β α : ℝ} (h : Public R g n β α)

theorem shot_room (R : Rules) (g n : ℕ) : (box R n).Room (driver R g n).A.P :=
  ⟨le_rfl,le_rfl⟩

include h

theorem shot_range : (driver R g n).A.InRange (box R n) := by
  have hn : 1024 ≤ size n := by exact_mod_cast h.window.large
  have hk : mainK n g ≤ 2*size n := by exact_mod_cast h.window.ceiling
  change max (Nat.clog 2 (2*n)) (10 + mainK n g + g) ≤ 5*size n
  unfold mainK at *
  omega

end Ten.Public
end PathPrinting.Electrical
