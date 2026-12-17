module

public import PathPrinting.CutBound
public import PathPrinting.DirectScript

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Cuts
open Physical CutSweep

variable {V A : Type} {G D : SimpleGraph V} {u p q d r l : ℕ}
  (a : Cuts G D) (label : V ↪ Word u) (B : Adapter V A p r l)
  (enc : V × Loc p q ↪ Word d) (s : V)

abbrev Aux := Work (u+u) (a.table label).length

/-- Use dummy endpoints for a non-port or a missing reply. The data used
to choose them do not include the answer word being written. -/
def endpoints (x : Word d) (ys : Replies r l) : V × V :=
  let e := Adapter.redirect enc s x
  (e.1,((B.decode e ys).getD (s,0)).1)

theorem selected (on : Bool) (x : Word d) (ys : Replies r l) :
    let z := endpoints B enc s x ys
    (B.batch enc s (fun _ _ => a.wire label z.1 z.2) on).out x ys =
      (B.batch enc s (a.wire label) on).out x ys := by
  cases on
  · rfl
  simp only [endpoints,Adapter.batch,ite_true,Adapter.deliver]
  cases h : Adapter.parse enc x with
  | none => rfl
  | some z =>
    rcases z with ⟨v,i|i⟩
    · simp only [Adapter.redirect,h]
      cases hb : B.decode (v,i) ys with
      | none => rfl
      | some z => rcases z with ⟨w,j⟩; rfl
    · rfl

/-- Execute the same two filter passes in every control sector. Only
the middle copy uses the control. Parsing, decoding and the middle XOR
remain register-wide operations. -/
def copyStep (on : Bool) (z : Bay d r l × a.Aux label) : Bay d r l × a.Aux label :=
  let t := z.1
  let v := pair label (endpoints B enc s t.1.1 t.2)
  let f := run (a.circuit label) v z.2
  let y := (B.batch enc s (fun _ _ => f.2.2.2) on).copy t
  (y,run (a.circuit label).reverse v f)

theorem copyStep_twice (on : Bool) (z : Bay d r l × a.Aux label) :
    a.copyStep label B enc s on (a.copyStep label B enc s on z) = z := by
  rcases z with ⟨⟨⟨x,y⟩,ys⟩,w⟩
  simp only [copyStep,reverse_run,Batch.copy,involutionPerm,Equiv.coe_fn_mk,xor_cancel]

def copyPerm (on : Bool) : Equiv.Perm (Bay d r l × a.Aux label) :=
  involutionPerm _ (a.copyStep_twice label B enc s on)

def blank : a.Aux label := CutSweep.clean _ _ (zero _) false

theorem copyPerm_clean (on : Bool) (t : Bay d r l) :
    a.copyPerm label B enc s on (t,a.blank label) =
      ((B.batch enc s (a.wire label) on).copy t,a.blank label) := by
  rcases t with ⟨⟨x,y⟩,ys⟩
  change a.copyStep label B enc s on _ = _
  simp only [copyStep,reverse_run,Batch.copy,involutionPerm,Equiv.coe_fn_mk]
  exact congrArg (fun w => (((x,xorWord y w),ys),a.blank label)) (a.selected label B enc s on x ys)

end PathPrinting.Electrical.Cuts
