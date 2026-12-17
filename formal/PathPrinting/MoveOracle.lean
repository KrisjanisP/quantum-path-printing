module

public import PathPrinting.BatchOracle
public import PathPrinting.AccessSwap

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Adapter
variable {V A : Type} {p q r l d : ℕ} (B : Adapter V A p r l)
  (enc : V × Loc p q ↪ Word d) (fallback : V) (retain : V → V → Bool) (home : A)

theorem batch_network :
    Computes home (2*(l+1)) (4*(l+1)+1)
      (fun O b => (B.batch enc fallback retain b).run O) := by
  let t := B.batch enc fallback retain
  exact Batch.controlled home (t true).first (t true).rest (fun b => (t b).out)

/-- One circuit for all raw oracles and both control sectors. The
auxiliary address returns home even with dirty answer registers. -/
theorem move_network :
    Computes home (4*(l+1)) (8*(l+1)+3)
      (fun O b => B.move O enc fallback retain b) := by
  have h := B.batch_network enc fallback retain home
  have he := (h.then_do (Computes.free home (cross d r l))).then_do h
  rw [show 2*(l+1)+0+2*(l+1) = 4*(l+1) by omega,
    show 4*(l+1)+1+1+(4*(l+1)+1) = 8*(l+1)+3 by omega] at he
  exact he

end PathPrinting.Physical.Adapter
