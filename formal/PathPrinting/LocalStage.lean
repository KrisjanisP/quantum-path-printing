module

public import PathPrinting.BranchKraus

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred

/-- A finite-outcome instrument with a piece of append-only output.
The branch index may refine the visible outcome. -/
structure Stage (E B C V : Type) [Fintype B] [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  op : B → E →ₗ[ℂ] E
  complete : ∀ u v, ∑ b, inner ℂ (op b u) (op b v) = inner ℂ u v
  out : B → Option C × List V

namespace Stage
variable {E B C V : Type} [Fintype B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Evaluate a terminal payoff on unnormalized selective states. -/
def eval (g : Stage E B C V) (w : List V) (v : E) (f : Option C × List V → E → ℝ) : ℝ :=
  ∑ b, f ((g.out b).1,w ++ (g.out b).2) (g.op b v)

open Classical in
def idle (pad : B) (s : Option C) : Stage E B C V where
  op b := if b = pad then LinearMap.id else 0
  complete u v := by
    rw [Finset.sum_eq_single pad]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  out _ := (s,[])

theorem eval_idle (pad : B) (s : Option C) (w : List V) (v : E)
    {f : Option C × List V → E → ℝ} (hf : ∀ z, f z 0 = 0) :
    (idle pad s).eval w v f = f (s,w) v := by
  classical
  rw [eval,Finset.sum_eq_single pad]
  · simp [idle]
  · intro b _ hb
    simp [idle,hb,hf]
  · simp

theorem energy (g : Stage E B C V) (v : E) : ∑ b, ‖g.op b v‖^2 = ‖v‖^2 := by
  have he := congrArg Complex.re (g.complete v v)
  rw [Complex.re_sum] at he
  change (∑ b, RCLike.re (inner ℂ (g.op b v) (g.op b v))) = RCLike.re (inner ℂ v v) at he
  simpa only [inner_self_eq_norm_sq] using he

end Stage
end PathPrinting.Deferred
