module

public import PathPrinting.TriadAccess
public import PathPrinting.ReversibleOrder

@[expose] public section
namespace PathPrinting.Blocks.Triad

inductive TurnGate (h : ℕ)
  | step (i : Fin h)
  | copy

def specialize {h : ℕ} (y : Addr h) : TurnGate h → Ripple.Gate h
  | .step i => .step i (Ripple.borrow y.val i.val)
  | .copy => .copy

theorem step_tap {h : ℕ} (y : Addr h) (i : Fin h) :
    specialize y (.step i) =
      .step i (fun x c => if y.val.testBit i.val then (!x || c) else (!x && c)) := rfl

def turnPrefix (h : ℕ) : (k : ℕ) → k ≤ h → List (TurnGate h)
  | 0, _ => []
  | k+1, hk => turnPrefix h k (by omega) ++ [.step ⟨k,hk⟩]

def turn (h : ℕ) : List (TurnGate h) :=
  let steps := turnPrefix h h le_rfl
  steps ++ [.copy] ++ steps.reverse

private theorem turnPrefix_length {h : ℕ} (k : ℕ) (hk : k ≤ h) :
    (turnPrefix h k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [turnPrefix,List.length_append,ih]; rfl

theorem turn_length (h : ℕ) : (turn h).length = 2*h+1 := by
  simp [turn,turnPrefix_length,Nat.two_mul,Nat.add_assoc]

private theorem specialize_prefix {h : ℕ} (y : Addr h) (k : ℕ) (hk : k ≤ h) :
    (turnPrefix h k hk).map (specialize y) = Ripple.prefixSteps h (Ripple.borrow y.val) k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [turnPrefix,Ripple.prefixSteps,List.map_append,ih]
    rfl

theorem turn_run {h : ℕ} (x y : Addr h) (t : Bool) :
    Ripple.Code.run ((turn h).map (specialize y)) (Ripple.blank x t) =
      Ripple.blank x (t ^^ decide (x.val < y.val)) := by
  have he : (turn h).map (specialize y) = Ripple.program h (Ripple.borrow y.val) := by
    simp only [turn,Ripple.program,Ripple.steps,List.map_append,List.map_cons,List.map_nil,
      List.map_reverse,specialize_prefix,specialize]
  rw [he]
  exact Ripple.compare_run y.isLt x t

end PathPrinting.Blocks.Triad
