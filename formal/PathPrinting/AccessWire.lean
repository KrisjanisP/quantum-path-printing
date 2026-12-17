module

public import PathPrinting.AccessSwap

@[expose] public section
noncomputable section
namespace PathPrinting.Physical

abbrev Bay (d r l : ℕ) := Tape (Word d) r l d
abbrev Field (d r l : ℕ) := EuclideanSpace ℝ (Bay d r l)

variable {V A : Type} {G F : SimpleGraph V} {p q r l d : ℕ} {I : Type}

def phased (g : Equiv.Perm I) (plus : I → Bool) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun x i := if plus i then Ripple.permute g x i else -Ripple.permute g x i
  map_add' x y := by
    funext i
    cases h : plus i <;> simp [h,Ripple.permute,add_comm]
  map_smul' c x := by
    funext i
    cases h : plus i <;> simp [h,Ripple.permute]

theorem phased_energy [Fintype I] (g : Equiv.Perm I) (plus : I → Bool) (x : I → ℝ) :
    (∑ i, (phased g plus x i)^2) = ∑ i, (x i)^2 := by
  refine Eq.trans ?_ (g.symm.sum_comp (fun j => (x j)^2))
  apply Finset.sum_congr rfl
  intro i _
  cases h : plus i <;> simp [phased,h,Ripple.permute]

def waveMap [Fintype I] (g : (I → ℝ) →ₗ[ℝ] (I → ℝ)) :
    EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (g x.ofLp)
    map_add' := by intro x y; rw [WithLp.ofLp_add,map_add,WithLp.toLp_add]
    map_smul' := by intro c x; rw [WithLp.ofLp_smul,map_smul,WithLp.toLp_smul]; rfl }

namespace Adapter
variable (B : Adapter V A p r l) (O : A → Word r)
  (enc : V × Loc p q ↪ Word d) (fallback : V) (retain : V → V → Bool)
  (T : Set V) (pin : Word d → Bool)

def reflectBus : (Bay d r l → ℝ) →ₗ[ℝ] (Bay d r l → ℝ) :=
  phased (B.move O enc fallback retain true) (fun z => pin z.1.1)

/-- The vertex operation is padded by the identity on the complement
of the valid bus with both scratch registers clear. -/
def rotate : Field d r l →L[ℝ] Field d r l :=
  waveMap ((B.reflectBus O enc fallback retain pin).comp
    (padMap (ready d r l) (padMap (clean enc) (vertexMap p q T))))

theorem rotate_norm [Fintype V] {J E D : Type} [Fintype J] [Fintype E] [Fintype D]
    {L : Slots.Layout V J E D} (e : Wiring L p q)
    (hv : L.Valid (fun _ => (2:ℝ)^p) (2^q)) (v : Field d r l) :
    ‖B.rotate O enc fallback retain T pin v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  exact (phased_energy (B.move O enc fallback retain true) (fun z => pin z.1.1)
    (padMap (ready d r l) (padMap (clean enc) (vertexMap p q T)) v.ofLp)).trans
      (padMap_energy (ready d r l) _ (padMap_energy (clean enc) _ (e.vertex_energy T hv)) _)

variable {B O retain} {P : Ports G p} (h : B.Supplies O P) (hk : Keeps G F retain)

include h hk in
theorem Supplies.reflect (x : Pair d → ℝ) :
    B.reflectBus O enc fallback retain pin (Ripple.inject (ready d r l) x) =
      Ripple.inject (ready d r l) (signed (P.reciprocal F enc) pin x) := by
  funext z
  have hm := h.move_wave enc fallback hk true x
  change (if pin z.1.1 then Ripple.permute _ _ z else -Ripple.permute _ _ z) = _
  rw [hm]
  by_cases hz : ∃ i, ready d r l i = z
  · obtain ⟨i,rfl⟩ := hz
    rw [Ripple.inject_apply,Ripple.inject_apply]
    rfl
  · rw [Ripple.inject_outside _ _ _ hz,Ripple.inject_outside _ _ _ hz]
    simp

include h hk in
theorem Supplies.rotate (x : State d) :
    B.rotate O enc fallback retain T pin (place (ready d r l) x) =
      place (ready d r l) (turn enc T (P.reciprocal F enc) pin x) := by
  apply congrArg (WithLp.toLp 2)
  change B.reflectBus O enc fallback retain pin
    (padMap (ready d r l) _ (padVector (ready d r l) x.ofLp)) = _
  rw [padMap_vector]
  exact h.reflect enc fallback pin hk _

end Adapter
end PathPrinting.Physical
