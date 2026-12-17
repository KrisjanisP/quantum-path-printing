module

public import PathPrinting.McShane
public import PathPrinting.Dirichlet

@[expose] public section
noncomputable section
namespace PathPrinting.Flow

variable {V E : Type*} [Fintype E]

/-- Potential of an unmarked gap. This includes a singleton gap, with zero drop. -/
structure Gap (N : Net V E) (x y : V) where
  drop : ℝ
  p : V → ℝ
  start : p x = drop
  stop : p y = 0
  bounds : ∀ a, 0 ≤ p a ∧ p a ≤ drop
  cost : energy (grad N p) = drop

lemma Gap.of_electric {N : Net V E} {x y : V} {f : E → ℝ} (hf : Electric N x y f) :
    ∃ d : Gap N x y, d.drop = energy f := by
  obtain ⟨p, hp⟩ := hf.2
  obtain ⟨q, hq, hb, hx, hy⟩ := exists_clipped_potential hf.1 hp
  have hd : p x - p y = energy f :=
    potential_diff_eq_energy hf.1 (fun i => Or.inr (congrFun hp i))
  have he : grad N (fun a => q a - p y) = f := by
    rw [hq]
    ext i
    simp [grad]
  refine ⟨⟨energy f, fun a => q a - p y, by simpa [hx] using hd, by simp [hy],
    ?_, by rw [he]⟩, rfl⟩
  intro a
  constructor <;> linarith [hb a]

/-- Cost over the edges retained for the extension, omitting the marks. -/
def traceCost (N : Net V E) (C : Finset E) (B : V → V → ℝ) : ℝ :=
  ∑ e ∈ C, B (N.tail e) (N.head e)

/-- Boundary data for a suffix Y, with earlier vertices X. `near` pays for
oscillations within gaps. `far` pays for separating gaps at marks, at most
twice per gap. `front` reserves the first gap for the next join on the left. -/
structure Ramp (N : Net V E) (C : Finset E) (K : ℝ) (X Y : Set V) (x y : V) (m : ℝ) where
  T : ℝ
  front : ℝ
  p : V → ℝ
  near : V → V → ℝ
  far : V → V → ℝ
  hT : 0 ≤ T
  hfront : 0 ≤ front
  start : p x = T
  stop : p y = 0
  bounds : ∀ a ∈ Y, 0 ≤ p a ∧ p a ≤ T
  near_sq : PseudoSq near
  far_sq : PseudoSq far
  pair : ∀ a ∈ Y, ∀ b ∈ Y, (p a - p b)^2 ≤ near a b + T * far a b
  incoming : ∀ a ∈ X, ∀ b ∈ Y, T - p b ≤ front + far a b
  near_cost : traceCost N C near ≤ T - m
  far_cost : traceCost N C far ≤ (2*T - front)*K

end PathPrinting.Flow
