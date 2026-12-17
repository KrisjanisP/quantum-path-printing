module

public import PathPrinting.QueryList

@[expose] public section
namespace PathPrinting.Physical.Script

variable {A X : Type} {r l d : ℕ}

def run : Script A X r l d → (A → Word r) →
    ℕ × ℕ × (Bool → Equiv.Perm (Attached A X r l d))
  | [], _ => (0, 0, fun _ => Equiv.refl _)
  | .localOp g :: p, O =>
    let tail := run p O
    (tail.1, tail.2.1 + 1, fun b => (g b).trans (tail.2.2 b))
  | .call i :: p, O =>
    let tail := run p O
    (tail.1 + 1, tail.2.1, fun b => (access X l d i O).trans (tail.2.2 b))

theorem run_calls (p : Script A X r l d) (O : A → Word r) :
    (run p O).1 = count p := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a <;> simp [run, count, ih]

theorem run_length (p : Script A X r l d) (O : A → Word r) :
    (run p O).1 + (run p O).2.1 = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a <;> simp [run, Nat.add_comm, Nat.add_left_comm, ih]

theorem run_eval (p : Script A X r l d) (O : A → Word r) :
    (run p O).2.2 = eval p O := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a <;> simp [run, eval, ih]

end PathPrinting.Physical.Script
