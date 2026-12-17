module

public import PathPrinting.CutCopy

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Cuts
open Physical

inductive Part (A : Type) (d r l : ℕ)
  | plain (t : Physical.Script A (Word d) r l d)
  | copy

abbrev Plan (A : Type) (d r l : ℕ) := List (Part A d r l)

variable {V A : Type} {G D : SimpleGraph V} {u p q d r l : ℕ}
  (a : Cuts G D) (label : V ↪ Word u) (B : Adapter V A p r l)
  (enc : V × Loc p q ↪ Word d) (s : V)

def Part.erase : Part A d r l → Physical.Script A (Word d) r l d
  | .plain t => t
  | .copy => Script.free fun b => (B.batch enc s (a.wire label) b).copy

def Part.cost : Part A d r l → ℕ
  | .plain _ => 0
  | .copy => (a.circuit label).length + (a.circuit label).reverse.length

abbrev Station (A : Type) (d r l : ℕ) :=
  Attached A (Word d) r l d × a.Aux label

def Part.act (O : A → Word r) (on : Bool) :
    Part A d r l → Equiv.Perm (a.Station label A d r l)
  | .plain t => Equiv.prodCongr ((Script.run t O).2.2 on) (Equiv.refl _)
  | .copy => involutionPerm
      (fun z =>
        let w := a.copyStep label B enc s on (z.1.1,z.2)
        ((w.1,z.1.2),w.2))
      (by
        rintro ⟨⟨t,x⟩,w⟩
        have he := a.copyStep_twice label B enc s on (t,w)
        exact congrArg (fun y => ((y.1,x),y.2)) he)

theorem Part.clean (O : A → Word r) (on : Bool) (i : Part A d r l)
    (x : Attached A (Word d) r l d) :
    Part.act a label B enc s O on i (x,a.blank label) =
      (Physical.Script.eval (Part.erase a label B enc s i) O on x,a.blank label) := by
  cases i with
  | plain t => simp [act,erase,Script.run_eval]
  | copy =>
    exact congrArg (fun y => ((y.1,x.2),y.2)) (a.copyPerm_clean label B enc s on x.1)

def erase (t : Plan A d r l) := t.flatMap (Part.erase a label B enc s)
def cost (t : Plan A d r l) := (t.map (Part.cost a label)).sum

def perform (O : A → Word r) (on : Bool) : Plan A d r l → Equiv.Perm (a.Station label A d r l)
  | [] => Equiv.refl _
  | i :: t => (Part.act a label B enc s O on i).trans (perform O on t)

theorem perform_clean (O : A → Word r) (on : Bool) (t : Plan A d r l)
    (x : Attached A (Word d) r l d) :
    a.perform label B enc s O on t (x,a.blank label) =
      ((Script.run (a.erase label B enc s t) O).2.2 on x,a.blank label) := by
  simp only [Script.run_eval,erase]
  induction t generalizing x with
  | nil => rfl
  | cons i t ih =>
    rw [perform,Equiv.trans_apply,Part.clean,ih,List.flatMap_cons,Physical.Script.eval_append]
    rfl

/-- Address preparation never consults the deletion predicate. -/
def batchPlan (home : A) : Plan A d r l :=
  let c := (B.batch enc s (fun _ _ => true) true).computeScript home
  [.plain c,.copy,.plain (Script.inverse c)]

def movePlan (home : A) : Plan A d r l :=
  let t := batchPlan B enc s home
  t ++ [.plain (Script.free (cross d r l))] ++ t

theorem compute_same (home : A) (f g : V → V → Bool) :
    (B.batch enc s f true).computeScript home = (B.batch enc s g true).computeScript home := by
  have he (is : List (Fin l)) :
      (B.batch enc s f true).sweepScript home is = (B.batch enc s g true).sweepScript home is := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [Physical.Batch.sweepScript,Physical.Batch.sweepScript,ih]
      rfl
  rw [Physical.Batch.computeScript,Physical.Batch.computeScript,he]
  rfl

theorem erase_batch (home : A) :
    a.erase label B enc s (batchPlan B enc s home) =
      B.batchScript enc s (a.wire label) home := by
  simp only [erase,batchPlan,List.flatMap_cons,List.flatMap_nil,Part.erase,
    List.append_nil,Adapter.batchScript,Physical.Batch.controlledScript,List.append_assoc]
  rw [compute_same B enc s home (fun _ _ => true) (a.wire label)]
  rfl

theorem erase_move (home : A) :
    a.erase label B enc s (movePlan B enc s home) =
      B.moveScript enc s (a.wire label) home := by
  simp only [erase,movePlan,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,Part.erase,
    List.append_nil,Adapter.moveScript]
  rw [← erase_batch]
  rfl

theorem batch_cost (home : A) :
    a.cost label (batchPlan B enc s home) = rate u a.edges.length := by
  simp only [cost,batchPlan,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Part.cost,zero_add,add_zero,control_length]

theorem move_cost (home : A) :
    a.cost label (movePlan B enc s home) = 2*rate u a.edges.length := by
  simp only [cost,movePlan,List.map_append,List.sum_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Part.cost,add_zero]
  rw [two_mul,← a.batch_cost label B enc s home]
  rfl

end PathPrinting.Electrical.Cuts
