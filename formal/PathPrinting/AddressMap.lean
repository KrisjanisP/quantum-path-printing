module

public import PathPrinting.VertexMirror
public import PathPrinting.SignedSwap
public import PathPrinting.OrthogonalPad

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
open Slots

abbrev Pair (d : ℕ) := Word d × Word d
abbrev State (d : ℕ) := EuclideanSpace ℝ (Pair d)

variable {V A E D : Type} {p q d : ℕ} {L : Slots.Layout V A E D}

/-- Local H sweeps and the negative swap, bypassed at targets. -/
def vertexMap (p q : ℕ) (T : Set V) :
    (V × Loc p q → ℝ) →ₗ[ℝ] (V × Loc p q → ℝ) := by
  classical
  exact {
    toFun := fun x j => byVertex T (fun v i => x (v,i)) j.1 j.2
    map_add' := by
      intro x y
      funext ⟨v,j⟩
      by_cases h : v ∈ T
      · simp [byVertex,h]
      · simp [byVertex,h,mirror_eq,mul_add,Finset.sum_add_distrib]
        ring
    map_smul' := by
      intro c x
      funext ⟨v,j⟩
      by_cases h : v ∈ T
      · simp [byVertex,h]
      · simp only [byVertex,h,↓reduceIte,mirror_eq,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
        simp only [mul_sub,Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring }

def signedMap (f : Word d → Word d) (pin : Word d → Bool) :
    (Pair d → ℝ) →ₗ[ℝ] (Pair d → ℝ) where
  toFun := signed f pin
  map_add' x y := by
    funext z
    cases h : pin z.1 <;> simp [signed,Ripple.permute,h,add_comm]
  map_smul' c x := by
    funext z
    cases h : pin z.1 <;> simp [signed,Ripple.permute,h]

theorem signed_energy (f : Word d → Word d) (pin : Word d → Bool) (x : Pair d → ℝ) :
    (∑ z, (signedMap f pin x z)^2) = ∑ z, (x z)^2 := by
  refine Eq.trans ?_ ((exchange f).symm.sum_comp (fun j => (x j)^2))
  apply Finset.sum_congr rfl
  intro z _
  change (signed f pin x z)^2 = _
  cases h : pin z.1 <;> simp [signed,Ripple.permute,h]

def turnMap (enc : V × Loc p q ↪ Word d) (T : Set V)
    (f : Word d → Word d) (pin : Word d → Bool) :=
  (signedMap f pin).comp (padMap (clean enc) (vertexMap p q T))

def turn (enc : V × Loc p q ↪ Word d) (T : Set V)
    (f : Word d → Word d) (pin : Word d → Bool) : State d →L[ℝ] State d :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (turnMap enc T f pin x.ofLp)
    map_add' := by intro x y; rw [WithLp.ofLp_add,map_add,WithLp.toLp_add]
    map_smul' := by intro c x; rw [WithLp.ofLp_smul,map_smul,WithLp.toLp_smul]; rfl }

variable [Fintype V] [Fintype A] [Fintype E] [Fintype D]

theorem Wiring.vertex_map (e : Wiring L p q) (T : Set V)
    (hv : L.Valid (fun _ => (2:ℝ)^p) (2^q)) {α : ℝ} (ha : α ≠ 0)
    (x : Space A E D) :
    vertexMap p q T (x.ofLp ∘ e.index.symm) =
      (x - (2:ℝ) • (L.vertexProjector (2^q) α T).map x).ofLp ∘ e.index.symm := by
  classical
  funext ⟨v,j⟩
  exact congrFun (congrFun (e.vertex_eq T hv ha x) v) j

theorem Wiring.vertex_energy (e : Wiring L p q) (T : Set V)
    (hv : L.Valid (fun _ => (2:ℝ)^p) (2^q)) (v : V × Loc p q → ℝ) :
    (∑ j, (vertexMap p q T v j)^2) = ∑ j, (v j)^2 := by
  let x : Space A E D := WithLp.toLp 2 (v ∘ e.index)
  let Q := L.vertexProjector (2^q) 1 T
  have hx : x.ofLp ∘ e.index.symm = v := by funext j; simp [x]
  have hn := Reflection.reflect_norm_sq Q x
  have he : x - (2:ℝ) • Q.map x = -Reflection.reflect Q x := by
    simp [Reflection.reflect]
  have hn' : ‖x - (2:ℝ) • Q.map x‖^2 = ‖x‖^2 := by rw [he,norm_neg,hn]
  rw [← hx,e.vertex_map T hv (one_ne_zero : (1:ℝ) ≠ 0)]
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at hn'
  exact (e.index.symm.sum_comp (fun i => ((x - (2:ℝ) • Q.map x) i)^2)).trans
    (hn'.trans (e.index.symm.sum_comp (fun i => (x i)^2)).symm)

theorem Wiring.turn_norm (e : Wiring L p q) (T : Set V)
    (hv : L.Valid (fun _ => (2:ℝ)^p) (2^q))
    (enc : V × Loc p q ↪ Word d) (f : Word d → Word d) (pin : Word d → Bool)
    (x : State d) : ‖turn enc T f pin x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  exact (signed_energy f pin (padMap (clean enc) (vertexMap p q T) x.ofLp)).trans
    (padMap_energy (clean enc) _ (e.vertex_energy T hv) x.ofLp)

end PathPrinting.Physical
