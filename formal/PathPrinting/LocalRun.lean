module

public import PathPrinting.LocalStage
public import PathPrinting.GramBins

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Stage
variable {B C V I W H : Type} [Fintype B] [Fintype I] [Fintype W]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Project by any finite-valued function of the address and basis
index. The remaining subsystem H need not have finite dimension. -/
def project (label : I → W → B) (b : B) : Joint I W H →ₗ[ℂ] Joint I W H where
  toFun v := WithLp.toLp 2 fun i => bin (label i) b (v i)
  map_add' u v := by
    classical
    ext i k
    by_cases h : label i k = b <;> simp [bin,h]
  map_smul' c v := by
    classical
    ext i k
    by_cases h : label i k = b <;> simp [bin,h]

/-- A gate followed by a computational-basis measurement and an
outcome-dependent classical transition. A constant label realizes
a deterministic gate, and ignoring the label discards the outcome. -/
def observe (U : Joint I W H →ₗᵢ[ℂ] Joint I W H) (label : I → W → B)
    (reply : B → Option C × List V) : Stage (Joint I W H) B C V where
  op b := (project label b).comp U.toLinearMap
  complete u v := by
    change (∑ b, inner ℂ (WithLp.toLp 2 fun i => bin (label i) b (U u i))
      (WithLp.toLp 2 fun i => bin (label i) b (U v i))) = _
    conv_lhs => arg 2; ext b; rw [PiLp.inner_apply]
    rw [Finset.sum_comm,← U.inner_map_map u v,PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => bin_inner _ _ _
  out := reply

theorem observe_apply [DecidableEq B] (U : Joint I W H →ₗᵢ[ℂ] Joint I W H)
    (label : I → W → B) (reply : B → Option C × List V)
    (v : Joint I W H) (b : B) (i : I) (k : W) :
    (observe U label reply).op b v i k = if label i k = b then U v i k else 0 := by
  by_cases h : label i k = b <;> simp [observe,project,bin,h]

theorem gate (U : Joint I W H →ₗᵢ[ℂ] Joint I W H) (b : B)
    (reply : B → Option C × List V) (v : Joint I W H) :
    (observe U (fun _ _ => b) reply).op b v = U v := by
  classical
  ext i k
  rw [observe_apply,ite_eq_left rfl]

end PathPrinting.Deferred.Stage
