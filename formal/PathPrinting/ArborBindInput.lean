module

public import PathPrinting.ArborRelay

@[expose] public section
namespace PathPrinting.Physical.Script

variable {A X Y : Type} {r l d : ℕ}

/-- View the extra address component as part of the tape input. -/
def bundle : Attached (A × Y) X r l d ≃ Attached A (X × Y) r l d where
  toFun z := ((((z.1.1.1,z.2.2),z.1.1.2),z.1.2),z.2.1)
  invFun z := (((z.1.1.1.1,z.1.1.2),z.1.2),z.2,z.1.1.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def stow (p : Script A (X × Y) r l d) : Script (A × Y) X r l d :=
  match p with
  | [] => []
  | .call i :: p => .call i :: stow p
  | .localOp g :: p =>
    .localOp (fun b => bundle.trans ((g b).trans bundle.symm)) :: stow p

theorem stow_count (p : Script A (X × Y) r l d) : p.stow.count = p.count := by
  induction p with
  | nil => rfl
  | cons op p ih => cases op <;> simp only [stow, count, ih]

theorem stow_length (p : Script A (X × Y) r l d) : p.stow.length = p.length := by
  induction p with
  | nil => rfl
  | cons op p ih => cases op <;> simp only [stow, List.length_cons, ih]

theorem stow_eval (p : Script A (X × Y) r l d) (O : A → Word r) (b : Bool)
    (x : X) (v : Word d) (ys : Replies r l) (a : A) (y : Y) :
    p.stow.eval (fun z => O z.1) b (((x,v),ys),a,y) =
      bundle.symm (p.eval O b ((((x,y),v),ys),a)) := by
  suffices h : ∀ s : Attached (A × Y) X r l d,
      p.stow.eval (fun z => O z.1) b s = bundle.symm (p.eval O b (bundle s)) from h _
  intro s
  induction p generalizing s with
  | nil => exact (bundle.symm_apply_apply s).symm
  | cons op p ih =>
    cases op with
    | localOp g =>
      simp only [stow, eval, Equiv.trans_apply]
      rw [ih, Equiv.apply_symm_apply]
    | call i =>
      have h : bundle (access X l d i (fun z => O z.1) s) =
          access (X × Y) l d i O (bundle s) := by
        cases i <;> rfl
      simp only [stow, eval, Equiv.trans_apply]
      rw [ih, h]

end PathPrinting.Physical.Script
