module

public import PathPrinting.ArborRowEngine
public import PathPrinting.ArborRowSignals

@[expose] public section
namespace PathPrinting.Bits.Flat

variable {b : ℕ}

def spin (b : ℕ) : ℕ → Store (width b) → Store (width b)
  | 0, v => v
  | i+1, v => spin b i (fire (Schedule.square b) (roundDepth b) v)

/-- Generate a single threshold in slot zero, by resetting either dirty
input, then overwriting one vector throughout all the arithmetic rounds. -/
def phase (s : ClockIn b) (i : ℕ) (v : Store (width b)) : Store (width b) :=
  let a := fire (Schedule.initial b) (roundDepth b) (reset s v)
  fire (Schedule.finish b) (roundDepth b) (spin b i a)

def output (b : ℕ) (v : Store (width b)) : BitVec (width b) :=
  immediate.wordAt (live (liveDeck v)) 0

theorem spin_eq (b i : ℕ) (v : Store (width b)) :
    liveDeck (spin b i v) = (immediate.indexed b).squares i (liveDeck v) := by
  induction i generalizing v with
  | zero => rfl
  | succ i ih =>
    rw [spin,ih,fire_eq,Schedule.fire_eq _ (Schedule.square_len b)]
    rfl

theorem phase_eq (s : ClockIn b) (i : ℕ) (v : Store (width b)) :
    liveDeck (phase s i v) = (immediate.indexed b).stage s i (liveDeck v) := by
  rw [phase,fire_eq,Schedule.fire_eq _ (Schedule.finish_len b),spin_eq,
    fire_eq,Schedule.fire_eq _ (Schedule.initial_len b),reset_eq,immediate.resetFast_eq]
  rfl

theorem output_eq (s : ClockIn b) (i : ℕ) (v : Store (width b)) :
    output b (phase s i v) = threshold b i s := by
  rw [output,phase_eq,immediate.Engine.stage_word]

/-- Decide a borrow tap from the addressed bit of the last live vector.
`output` only packages this bit view for comparison with the specification. -/
theorem borrow_bit (b : ℕ) (v : Store (width b)) (j : Fin b) :
    Ripple.borrow (output b v).toNat j.val =
      fun x c => if view v.2 v.1 (0,Fin.castLE (show b ≤ width b by unfold width; omega) j)
        then (!x || c) else (!x && c) := by
  funext x c
  rw [Ripple.borrow,BitVec.testBit_toNat,output,immediate.wordAt_bit _ _
    (⟨j.val,by unfold width; omega⟩ : Fin (width b))]
  rfl

end PathPrinting.Bits.Flat
