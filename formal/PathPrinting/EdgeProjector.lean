module

public import PathPrinting.Slots
public import PathPrinting.Reflection

@[expose] public section
noncomputable section
namespace PathPrinting.Slots
open scoped BigOperators RealInnerProductSpace

variable {V A E D : Type} [Fintype A] [Fintype E] [Fintype D]

def edgeCoord {A E D : Type} [Fintype A] [Fintype E] [Fintype D]
    (x : Space A E D) : Idx A E D → ℝ
  | .inl a => x (.inl a)
  | .inr (.inl (e, t)) => (x (.inr (.inl (e, t))) - x (.inr (.inl (e, !t)))) / 2
  | .inr (.inr _) => 0

def edgeMap (A E D : Type) [Fintype A] [Fintype E] [Fintype D] :
    Space A E D →ₗ[ℝ] Space A E D where
  toFun x := WithLp.toLp 2 (edgeCoord x)
  map_add' x y := by
    ext i
    rcases i with a | ⟨e, t⟩ | d <;> simp [edgeCoord]; ring
  map_smul' r x := by
    ext i
    rcases i with a | ⟨e, t⟩ | d <;> simp [edgeCoord]; ring

def edgeProjector (A E D : Type) [Fintype A] [Fintype E] [Fintype D] :
    Reflection.Projector (Space A E D) where
  map := edgeMap A E D
  symmetric x y := by
    simp only [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [edgeMap, edgeCoord, Finset.sum_add_distrib]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  idem x := by
    ext i
    rcases i with a | ⟨e, t⟩ | d
    · rfl
    · cases t <;> simp [edgeMap, edgeCoord] <;> ring
    · rfl

def start (E D : Type) [Fintype E] [Fintype D] (α : ℝ) (b : A → ℝ) : Space A E D :=
  WithLp.toLp 2 (fun i => match i with | .inl a => α * b a | .inr _ => 0)

lemma start_fixed (α : ℝ) (b : A → ℝ) :
    (edgeProjector A E D).map (start E D α b) = start E D α b := by
  ext i
  rcases i with a | ⟨e, t⟩ | d
  · rfl
  · cases t <;> simp [edgeProjector, edgeMap, edgeCoord, start]
  · rfl

lemma start_norm_sq (α : ℝ) (b : A → ℝ) :
    ‖start E D α b‖^2 = α^2 * ∑ a, (b a)^2 := by
  rw [norm_sq, Finset.mul_sum]
  simp [start]
  apply Finset.sum_congr rfl
  intro a _
  ring

def Layout.residual (L : Layout V A E D) (h α : ℝ) (b : A → ℝ) (f : V → ℝ) : Space A E D :=
  start E D α b - (2 : ℝ) • (edgeProjector A E D).map (L.lift h α f)

@[simp] lemma Layout.residual_pin (L : Layout V A E D) (h α : ℝ) (b : A → ℝ) (f : V → ℝ) (a : A) :
    L.residual h α b f (.inl a) = α * (b a - f (L.pin a)) := by
  simp [Layout.residual, edgeProjector, edgeMap, edgeCoord, start, Layout.lift, Layout.isAux, Layout.owner]
  ring

@[simp] lemma Layout.residual_tail (L : Layout V A E D) (h α : ℝ) (b : A → ℝ) (f : V → ℝ) (e : E) :
    L.residual h α b f (.inr (.inl (e, true))) = -α * Real.sqrt h / 2 * Flow.grad L.G f e := by
  simp [Layout.residual, edgeProjector, edgeMap, edgeCoord, start, Layout.lift, Layout.isAux, Layout.owner, Flow.grad]
  ring

@[simp] lemma Layout.residual_head (L : Layout V A E D) (h α : ℝ) (b : A → ℝ) (f : V → ℝ) (e : E) :
    L.residual h α b f (.inr (.inl (e, false))) = α * Real.sqrt h / 2 * Flow.grad L.G f e := by
  simp [Layout.residual, edgeProjector, edgeMap, edgeCoord, start, Layout.lift, Layout.isAux, Layout.owner, Flow.grad]
  ring

@[simp] lemma Layout.residual_spare (L : Layout V A E D) (h α : ℝ) (b : A → ℝ) (f : V → ℝ) (d : D) :
    L.residual h α b f (.inr (.inr d)) = 0 := by
  simp [Layout.residual, edgeProjector, edgeMap, edgeCoord, start]

lemma Layout.residual_norm_sq (L : Layout V A E D) (h α : ℝ) (b : A → ℝ) (f : V → ℝ) (hh : 0 ≤ h) :
    ‖L.residual h α b f‖^2 = α^2 * ((∑ a, (b a - f (L.pin a))^2) + h / 2 * Flow.energy (Flow.grad L.G f)) := by
  rw [norm_sq]
  simp [Flow.energy]
  have hsqrt := Real.sq_sqrt hh
  rw [mul_add, Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    ring
  · apply Finset.sum_congr rfl
    intro e _
    ring_nf
    rw [hsqrt]
    ring

lemma Layout.slot_objective [Fintype V] (L : Layout V A E D) (c : V → ℝ) (h α τ : ℝ)
    (b : A → ℝ) (f : V → ℝ) (hh : 0 ≤ h) (hv : L.Valid c h) :
    Reflection.objective (edgeProjector A E D) (start E D α b) (L.lift h α f) τ =
      α^2 * ((∑ a, (b a - f (L.pin a))^2) + (h / 2) *
        (Flow.energy (Flow.grad L.G f) + τ * ∑ v, c v * (f v)^2)) := by
  change ‖L.residual h α b f‖^2 + τ * ‖L.lift h α f‖^2 = _
  rw [L.residual_norm_sq h α b f hh, L.lift_norm_sq c h α hv hh f]
  ring
