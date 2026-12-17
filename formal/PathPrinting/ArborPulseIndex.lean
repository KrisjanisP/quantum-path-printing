module

public import PathPrinting.ArborPulseFlow

@[expose] public section
namespace PathPrinting.Bits.immediate

variable {b k : ℕ}

/-- Convert one emitted threshold to one bit write. The seven rows
contain the clock, the threshold and five zero words, respectively. -/
def put (s : ClockIn b) (x : BitVec (width b)) : Line 7 (width b) :=
  fun p => ⟨.const (if p.1.val = 0 then (clock b s).getLsbD p.2.val else
    p.1.val = 1 && x.getLsbD p.2.val),.const false,.const false,fun a _ _ => a⟩

theorem put_eq (s : ClockIn b) (i : ℕ) : put s (threshold b i s) = line s i := by
  rw [line_eq]
  funext ⟨j,r⟩
  fin_cases j <;> rfl

/-- These lists are observations of the serial protocol. Each emitted
threshold suffices to select all seven rows before the next stage. -/
def blocks : {k : ℕ} → Chain b k → List (ℕ × Slice b)
  | _, .nil => []
  | i+1, .next q p => (i,q) :: blocks p

def block (s : ClockIn b) (y : ℕ × BitVec (width b)) : ℕ × Slice b :=
  (y.1,⟨(put s y.2).issue true,false⟩)

theorem blocks_injective : Function.Injective (blocks (b := b) (k := k)) := by
  intro u
  induction u with
  | nil => intro v _; cases v; rfl
  | next q p ih =>
    intro v h
    cases v with
    | next r t =>
      simp only [blocks,List.cons.injEq,Prod.mk.injEq,true_and] at h
      rw [h.1,ih h.2]

theorem blocks_eq (s : ClockIn b) (k : ℕ) :
    (trace s (k*(k+1)) (start s k)).map (List.map (block s)) =
      some (blocks (immediate s k).phases) := by
  rw [trace_start,Option.map_some,List.map_map]
  change some _ = some (blocks (phases s k))
  induction k with
  | zero => rfl
  | succ k ih =>
    have ht := Option.some.inj ih
    rw [List.range_succ,List.reverse_append,List.map_append,ht]
    simp only [List.reverse_singleton,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,Function.comp_apply,block,put_eq,phases,blocks]

theorem cursor_cost (s : ClockIn b) (h : k ≤ b) :
    k*(k+1) ≤ (immediate s k).cost := by
  rw [immediate_cost]
  exact Nat.mul_le_mul_left _ (by unfold width; omega)

end PathPrinting.Bits.immediate
