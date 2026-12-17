module

public import PathPrinting.TableSupport
public import PathPrinting.WriterMetered

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Settings

variable {V : Type} [Fintype V] [LinearOrder V] {c : V → ℕ} {r b A : ℕ} {α : ℝ}

/-- Timeout is a distinct status. Running out of ticks before the
timeout test is impossible at every cap, including zero. -/
theorem console_halts (P : Settings) (G : SimpleGraph V) (B : Bank V c)
    (hc : ∀ v, 0 < c v) (hr : 0 < r) (ha : 1 ≤ A) (b : ℕ) (α : ℝ)
    (s t : V) (d : ℕ) :
    ∀ z ∈ ((P.console G B r b A α).limited (cycleFuel b α d)
        (P.initial b A α s t) d).support, z.1.1 ≠ some false := by
  rw [P.console_eq G B hc hr ha, P.linear_eq G B hc hr ha]
  apply Scribe.no_false
  rw [P.slotStream]
  intro z hz
  obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  rfl

end PathPrinting.Balls.Settings
