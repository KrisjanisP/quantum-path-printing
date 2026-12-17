module

public import PathPrinting.ArborRowFrame

@[expose] public section
namespace PathPrinting.Bits.Flat

variable {d w : ℕ}

/-- Execute the cursor with a vector accumulator, not function updates. -/
def run (f : ℕ → Option (Write d w)) (k : ℕ) (v : Flat d w) : Flat d w :=
  go k 0 v
where
  go : ℕ → ℕ → Flat d w → Flat d w
    | 0, _, v => v
    | k + 1, i, v =>
      let next := match f i with
        | some u => tick u v
        | none => v
      go k (i + 1) next

private theorem run_go_view (f : ℕ → Option (Write d w)) (k i : ℕ) (v : Flat d w) :
    view (run.go f k i v) = execute.go f k i (view v) := by
  induction k generalizing i v with
  | zero => rfl
  | succ k ih =>
    cases h : f i with
    | none => simp only [run.go, execute.go, h, ih]
    | some u => simp only [run.go, execute.go, h, ih, tick_view]

theorem run_view (f : ℕ → Option (Write d w)) (k : ℕ) (v : Flat d w) :
    view (run f k v) = execute f k (view v) :=
  run_go_view f k 0 v

end PathPrinting.Bits.Flat
