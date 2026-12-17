module

public import PathPrinting.CutWire
public import PathPrinting.ShotBounds

@[expose] public section
namespace PathPrinting.Electrical
open Physical CutSweep

variable {V : Type} {G D : SimpleGraph V} {u : ℕ}

namespace Cuts
variable (a : Cuts G D) (label : V ↪ Word u)

/-- Use the predicate as a control, then return its target bit and
scratch to zero. The controlled operation itself is billed separately. -/
def control {Y : Type} (x y : V) (act : Bool → Y → Y) (v : Y) :=
  let t := a.execute label x y false
  let r := act t.2.2.2 v
  (run (a.circuit label).reverse (pair label (x,y)) t,r)

theorem control_eq {Y : Type} (x y : V) (act : Bool → Y → Y) (v : Y) :
    a.control label x y act v =
      (CutSweep.clean _ _ (zero _) false,act (a.wire label x y) v) := by
  simp only [control,wire,execute,reverse_run]

def rate (u d : ℕ) := 2*((16*u+12)*d+2)

theorem control_length :
    (a.circuit label).length + (a.circuit label).reverse.length = rate u a.edges.length := by
  rw [List.length_reverse,circuit_length,rate,two_mul]

theorem rate_mono {d m : ℕ} (h : d ≤ m) : rate u d ≤ rate u m := by
  unfold rate
  gcongr

end Cuts

theorem Permit.filter_bound {P : Balls.Settings} {b : Bounds} {q : ℕ}
    (t : Permit b G D P q) (label : V ↪ Word u) :
    Adapter.Keeps G D (t.cuts.wire label) ∧
    (t.cuts.circuit label).length + (t.cuts.circuit label).reverse.length ≤ Cuts.rate u b.depth ∧
    Fintype.card (Work (u+u) (t.cuts.table label).length) ≤ 2^(2*u+4*b.depth+3) := by
  rw [Cuts.control_length,Cuts.circuit_card]
  exact ⟨t.cuts.wire_keeps label,Cuts.rate_mono t.length,
    Nat.pow_le_pow_right (by decide) (by have := t.length; omega)⟩

end PathPrinting.Electrical
