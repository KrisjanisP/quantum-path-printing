module

public import PathPrinting.GramPanel

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Panel
open Adversary
variable {I X E A J R : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    (c : Circuit I A E J R) (o : X → I → A) (T : ℕ)

def record : Place I X T → E
  | (false,t,x,i) => c.state t.val (o x) i
  | (true,t,x,i) => c.oracle (o x i) (c.state t.val (o x) i)

theorem valid_record : Valid o (record c o T) where
  start _ _ _ := rfl
  mass b t x := by
    cases b <;> simp only [record,LinearIsometry.norm_map,c.normalized]
  answer t u x y i j ha := by
    simp only [record,ha,LinearIsometry.inner_map_map]
  next t x y := (c.step_inner t.val
    (fun i => c.oracle (o x i) (c.state t.val (o x) i))
    (fun i => c.oracle (o y i) (c.state t.val (o y) i))).symm

end PathPrinting.Deferred.Panel
