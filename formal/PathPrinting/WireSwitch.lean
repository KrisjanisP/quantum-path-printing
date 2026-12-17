module

public import PathPrinting.ReversibleRegister
public import PathPrinting.MixEnergy

@[expose] public section
noncomputable section
namespace PathPrinting.Ripple
variable {b : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A single use of the walk with the target bit as control. -/
def control (U : H →L[ℝ] H) (x : Label b → H) := fun y =>
  if y.2.2 then U (x y) else x y

def pulses (U : H →L[ℝ] H) : ℕ → (Label b → H) → Label b → H
  | 0, x => x
  | r+1, x => control U (pulses U r x)

theorem pulses_apply (U : H →L[ℝ] H) (r : ℕ) (x : Label b → H) (y : Label b) :
    pulses U r x y = if y.2.2 then (U^r) (x y) else x y := by
  induction r with
  | zero => simp [pulses]
  | succ r ih =>
    cases he : y.2.2 <;> simp [pulses,control,ih,he,pow_succ',mul_apply_eq_comp]

theorem pulses_clean (U : H →L[ℝ] H) (r : ℕ) (x : Pair b → H) :
    pulses U r (inject (clean b) x) =
      inject (clean b) (fun y => if y.2 then (U^r) (x y) else x y) := by
  funext y
  rw [pulses_apply]
  by_cases hy : ∃ i, clean b i = y
  · obtain ⟨i,rfl⟩ := hy
    rw [inject_apply,inject_apply]
    rfl
  · simp [inject,Function.extend_apply' _ _ _ hy]

def idle (x : Fin (2^b) → H) : Pair b → H :=
  fun y => if y.2 then 0 else x y.1

def load (x : Fin (2^b) → H) := inject (clean b) (idle x)

def select (p : Code b) (r : ℕ) (U : H →L[ℝ] H) (x : Label b → H) :=
  p.wave (pulses U r (p.wave x))

/-- Both scans are applied to all amplitudes. The entire register
including the control bit is clean after the second scan. -/
theorem select_eq {m : ℕ} (hm : m < 2^b) (k : ℕ) (U : H →L[ℝ] H)
    (x : Fin (2^b) → H) :
    select (program b (borrow m)) (2^k) U (load x) =
      load (Comparison.switch m k U x) := by
  rw [select,load,compare_wave hm,pulses_clean,compare_wave hm,load]
  congr 1
  funext ⟨j,t⟩
  by_cases hj : j.val < m <;> cases t <;>
    simp [permute,flip,idle,Comparison.switch,hj]

end PathPrinting.Ripple
