module

public import PathPrinting.BranchRead
public import PathPrinting.ReversibleBasis

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred
variable {I L D H R : Type} [NormedAddCommGroup H]

/-- Store histories coherently, with the query address still outermost. -/
def pack (e : L ↪ D) (v : L → Bank I H) : Joint I D H :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 (Ripple.inject e (fun l => v l i))

theorem pack_at (e : L ↪ D) (v : L → Bank I H) (i : I) (l : L) :
    pack e v i (e l) = v l i := Ripple.inject_apply e (fun l => v l i) l

theorem pack_zero (e : L ↪ D) (v : L → Bank I H) (i : I) {d : D} (hd : d ∉ Set.range e) :
    pack e v i d = 0 := Function.extend_apply' (fun l => v l i) (fun _ => 0) d hd

variable [Fintype I] [Fintype L] [Fintype D]

theorem pack_inner [InnerProductSpace ℂ H] (e : L ↪ D) (v u : L → Bank I H) :
    inner ℂ (pack e v) (pack e u) = ∑ l, inner ℂ (v l) (u l) := by
  simp only [PiLp.inner_apply]
  rw [Finset.sum_comm]
  symm
  exact Fintype.sum_of_injective e e.injective _ _
    (fun d hd => by simp [pack_zero e v _ hd]) (fun l => by simp [pack_at])

theorem pack_norm (e : L ↪ D) (v : L → Bank I H) :
    ∑ i, ‖pack e v i‖^2 = ∑ l, ‖v l‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_comm]
  symm
  exact Fintype.sum_of_injective e e.injective _ _
    (fun d hd => by simp [pack_zero e v _ hd]) (fun l => by simp [pack_at])

theorem pack_read [DecidableEq R] (e : L ↪ D) (v : L → Bank I H) (out : D → R) (r : R) :
    ‖yes out r (pack e v).ofLp‖^2 = ∑ l, if out (e l) = r then ‖v l‖^2 else 0 := by
  rw [yes_norm]
  symm
  exact Fintype.sum_of_injective e e.injective _ _
    (fun d hd => by simp [pack_zero e v _ hd])
    (fun l => by simp [pack_at,PiLp.norm_sq_eq_of_L2])

variable [InnerProductSpace ℂ H]

/-- Each history sector has its own controlled action on H. -/
def controlled (U : D → H ≃ₗᵢ[ℂ] H) : Bank D H →ₗᵢ[ℂ] Bank D H :=
  (LinearIsometryEquiv.piLpCongrRight 2 U).toLinearIsometry

omit [Fintype I] [Fintype L] in
theorem controlled_pack (e : L ↪ D) (v : L → Bank I H) (i : I) (U : D → H ≃ₗᵢ[ℂ] H)
    (w : L → Bank I H) (hw : ∀ l, w l i = U (e l) (v l i)) :
    controlled U (pack e v i) = pack e w i := by
  ext d
  change U d (pack e v i d) = pack e w i d
  by_cases hd : d ∈ Set.range e
  · obtain ⟨l,rfl⟩ := hd
    rw [pack_at,pack_at,hw]
  · rw [pack_zero _ _ _ hd,pack_zero _ _ _ hd,map_zero]

end PathPrinting.Deferred
