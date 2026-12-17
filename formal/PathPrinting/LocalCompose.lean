module

public import PathPrinting.LocalStage

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred

abbrev Strip (B : Type) (n : ℕ) := Fin n → B

namespace Stage
variable {E B C V : Type} [Fintype B] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}

private theorem split_sum {R : Type} [AddCommMonoid R] (f : B → Strip B n → R) :
    ∑ l : Strip B (n+1), f (l 0) (Fin.tail l) = ∑ b, ∑ a, f b a := by
  let e := Fin.consEquiv (n := n) (fun _ => B)
  rw [← e.sum_comp (fun l => f (l 0) (Fin.tail l)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  have ho : Fin.tail (e (b,a)) = a := Fin.tail_cons (α := fun _ => B) b a
  rw [ho]
  rfl

/-- Apply a local instruction and then a continuation determined solely
by its new control. The older output is not available to the continuation. -/
def chain (g : Stage E B C V) (k : Option C → Stage E (Strip B n) C V) :
    Stage E (Strip B (n+1)) C V where
  op l := ((k (g.out (l 0)).1).op (Fin.tail l)).comp (g.op (l 0))
  complete u v := by
    have he := split_sum (fun b a =>
      inner ℂ ((k (g.out b).1).op a (g.op b u)) ((k (g.out b).1).op a (g.op b v)))
    exact he.trans ((Finset.sum_congr rfl fun b _ =>
      (k (g.out b).1).complete _ _).trans (g.complete _ _))
  out l :=
    let c := g.out (l 0)
    let d := (k c.1).out (Fin.tail l)
    (d.1,c.2 ++ d.2)

theorem eval_chain (g : Stage E B C V) (k : Option C → Stage E (Strip B n) C V)
    (w : List V) (v : E) (f : Option C × List V → E → ℝ) :
    (g.chain k).eval w v f =
      g.eval w v (fun z u => (k z.1).eval z.2 u f) := by
  have he := split_sum (fun b a =>
    let d := (k (g.out b).1).out a
    f (d.1,(w ++ (g.out b).2) ++ d.2) ((k (g.out b).1).op a (g.op b v)))
  simpa only [chain,eval,LinearMap.comp_apply,List.append_assoc] using he

end Stage
end PathPrinting.Deferred
