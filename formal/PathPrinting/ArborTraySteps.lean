module

public import PathPrinting.ArborRelay

@[expose] public section
namespace PathPrinting.Physical.Ingress

variable {I J T : Type} {d r l : ℕ}

def actions (I : Type) (f : Word d → Replies r l → T → J → J)
    (hf : ∀ x ys g, Function.Involutive (f x ys g))
    (p : List T) : Script (I × J) (Word d) r l d :=
  p.map fun g => .localOp fun _ => Equiv.prodCongrRight fun x =>
    Equiv.prodCongrRight fun _ => involutionPerm (f x.1.1 x.2 g) (hf x.1.1 x.2 g)

theorem actions_size (I : Type) (f : Word d → Replies r l → T → J → J)
    (hf : ∀ x ys g, Function.Involutive (f x ys g)) (p : List T) :
    (actions I f hf p).count = 0 ∧ (actions I f hf p).length = p.length := by
  constructor
  · induction p with
    | nil => rfl
    | cons g p ih => exact ih
  · simp only [actions, List.length_map]

theorem actions_eval (f : Word d → Replies r l → T → J → J)
    (hf : ∀ x ys g, Function.Involutive (f x ys g)) (p : List T)
    (O : I × J → Word r) (on : Bool) (x v : Word d) (ys : Replies r l) (a : I) (j : J) :
    (actions I f hf p).eval O on (((x,v),ys),a,j) =
      (((x,v),ys),a,p.foldl (fun w g => f x ys g w) j) := by
  induction p generalizing j with
  | nil => rfl
  | cons g p ih => exact ih (f x ys g j)

theorem sandwich {K X : Type} (src : Script I X r l d) (dst : Script K X r l d)
    (short : Script I X r l d) (long : Script K X r l d) (O : I → Word r)
    (W : K → Word r) (b : Bool) (f g : Attached I X r l d → Attached K X r l d)
    (pre : ∀ t, dst.eval W b (f t) = g (src.eval O b t))
    (mid : ∀ t, long.eval W b (g t) = g (short.eval O b t)) (t : Attached I X r l d) :
    (dst ++ long ++ dst.inverse).eval W b (f t) =
      f ((src ++ short ++ src.inverse).eval O b t) := by
  simp only [Script.eval_append, Script.eval_inverse, Equiv.trans_apply]
  apply (Equiv.symm_apply_eq _).mpr
  rw [pre, mid, pre, Equiv.apply_symm_apply]

end PathPrinting.Physical.Ingress
