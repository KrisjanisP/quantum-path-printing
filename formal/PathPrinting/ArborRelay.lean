module

public import PathPrinting.ArborCapture

@[expose] public section
namespace PathPrinting.Physical.Script

variable {A Z X : Type} {r l d : ℕ}

/-- Carry an extra address component unchanged through every operation. -/
def relay (Z : Type) (p : Script A X r l d) : Script (A × Z) X r l d :=
  match p with
  | [] => []
  | .call i :: p => .call i :: relay Z p
  | .localOp g :: p =>
    let e := Equiv.prodAssoc (Tape X r l d) A Z
    .localOp (fun b => e.symm.trans ((Equiv.prodCongr (g b) (Equiv.refl Z)).trans e)) ::
      relay Z p

theorem relay_count (Z : Type) (p : Script A X r l d) : (relay Z p).count = p.count := by
  induction p with
  | nil => rfl
  | cons op p ih => cases op <;> simp only [relay, count, ih]

theorem relay_length (Z : Type) (p : Script A X r l d) : (relay Z p).length = p.length := by
  induction p with
  | nil => rfl
  | cons op p ih => cases op <;> simp only [relay, List.length_cons, ih]

theorem relay_eval (p : Script A X r l d) (O : A → Word r) (b : Bool)
    (x : Tape X r l d) (a : A) (z : Z) :
    (relay Z p).eval (fun y => O y.1) b (x,a,z) =
      let v := p.eval O b (x,a); (v.1,v.2,z) := by
  induction p generalizing x a with
  | nil => rfl
  | cons op p ih =>
    cases op with
    | localOp g =>
      simp only [relay, eval, Equiv.trans_apply]
      exact ih (g b (x,a)).1 (g b (x,a)).2
    | call i =>
      have h : access X l d i (fun (y : A × Z) => O y.1) (x,a,z) =
          let v := access X l d i O (x,a); (v.1,v.2,z) := by
        cases i <;> rfl
      simp only [relay, eval, Equiv.trans_apply, h]
      exact ih (access X l d i O (x,a)).1 (access X l d i O (x,a)).2

end PathPrinting.Physical.Script
