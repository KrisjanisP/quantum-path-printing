module

public import PathPrinting.ArborRowRound
public import PathPrinting.ArborGateStage

@[expose] public section
namespace PathPrinting.Bits.Flat

variable {b : ℕ}

/-- Take each comparison bit from slot zero in the current bank, without
assembling the word. The ripple generator uses only indices below `b`. -/
def latched (v : Store (width b)) (i : ℕ) : Ripple.Stage b :=
  let test := Ripple.program b fun j =>
    if h : j < b then
      fun x c =>
        if view v.2 v.1 (0,Fin.castLE (show b ≤ width b by unfold width; omega) ⟨j,h⟩)
          then (!x || c) else (!x && c)
    else fun _ _ => false
  ⟨Comparison.wires b,test,2^i,Ripple.program b Ripple.nonzero⟩

private theorem prefixSteps_congr (f g : ℕ → Bool → Bool → Bool)
    (hfg : ∀ j < b, f j = g j) (k : ℕ) (hk : k ≤ b) :
    Ripple.prefixSteps b f k hk = Ripple.prefixSteps b g k hk := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Ripple.prefixSteps,Ripple.prefixSteps,ih (by omega),hfg k hk]

private theorem program_congr (f g : ℕ → Bool → Bool → Bool) (hfg : ∀ j < b, f j = g j) :
    Ripple.program b f = Ripple.program b g := by
  have hs : Ripple.steps b f = Ripple.steps b g := prefixSteps_congr f g hfg b le_rfl
  simp only [Ripple.program,hs]

theorem latched_eq (v : Store (width b)) (i : ℕ) :
    latched v i = Ripple.stage b (output b v).toNat i := by
  dsimp only [latched,Ripple.stage]
  congr 1
  apply program_congr
  intro j hj
  simpa only [dite_eq_left hj] using (borrow_bit b v (⟨j,hj⟩ : Fin b)).symm

end PathPrinting.Bits.Flat
