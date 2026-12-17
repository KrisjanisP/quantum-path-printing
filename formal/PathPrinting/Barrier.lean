module

public import PathPrinting.PathEnergy

@[expose] public section
noncomputable section
namespace PathPrinting.Locality
open SimpleGraph PathEnergy

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x : V} {v : ℕ → V}

/-- A voltage that is one at a specified vertex and zero on selected indices.
The energy budget applies to the whole graph. -/
def Barrier (G : SimpleGraph V) (x : V) (v : ℕ → V) (P : ℕ → Prop) (E : ℝ) : Prop :=
  ∃ f : V → ℝ, (∀ a, f a ∈ Set.Icc (0:ℝ) 1) ∧ f x = 1 ∧ energy G f ≤ E ∧
    ∀ j, P j → f (v j) = 0

lemma min_energy (G : SimpleGraph V) (f g : V → ℝ) :
    energy G (fun a => min (f a) (g a)) ≤ energy G f + energy G g := by
  classical
  unfold energy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  induction e using Sym2.ind with | _ a b =>
    simp only [dropSq_mk]
    have h : |min (f a) (g a) - min (f b) (g b)| ≤
        max |f a - f b| |g a - g b| := by
      apply abs_le.mpr
      have h₁ := abs_le.mp (le_max_left |f a - f b| |g a - g b|)
      have h₂ := abs_le.mp (le_max_right |f a - f b| |g a - g b|)
      rw [min_def, min_def]
      split_ifs <;> constructor <;> linarith
    have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, max_def] at hs
    split_ifs at hs <;> rw [sq_abs] at hs <;>
      linarith [sq_nonneg (f a - f b), sq_nonneg (g a - g b)]

variable {P Q : ℕ → Prop} {E F : ℝ}

lemma Barrier.empty (h : ∀ j, ¬ P j) (hE : 0 ≤ E) : Barrier G x v P E :=
  ⟨fun _ => 1, fun _ => ⟨zero_le_one, le_rfl⟩, rfl,
    (energy_one G).trans_le hE, fun j hj => (h j hj).elim⟩

lemma Barrier.mono (h : Barrier G x v P E) (hPQ : ∀ j, Q j → P j) (hEF : E ≤ F) :
    Barrier G x v Q F := by
  obtain ⟨f,hf,hx,he,hz⟩ := h
  exact ⟨f,hf,hx,he.trans hEF,fun j hj => hz j (hPQ j hj)⟩

lemma Barrier.union (h : Barrier G x v P E) (h' : Barrier G x v Q F) :
    Barrier G x v (fun j => P j ∨ Q j) (E+F) := by
  obtain ⟨f,hf,hx,he,hz⟩ := h
  obtain ⟨g,hg,hx',he',hz'⟩ := h'
  refine ⟨fun a => min (f a) (g a), fun a => ⟨le_min (hf a).1 (hg a).1,
    (min_le_left _ _).trans (hf a).2⟩, by simp [hx,hx'],
    (min_energy G f g).trans (add_le_add he he'), ?_⟩
  rintro j (hj | hj) <;> dsimp only
  · rw [hz j hj, min_eq_left (hg _).1]
  · rw [hz' j hj, min_eq_right (hf _).1]

/-- Cover a band by adjacent cells of size d. The two sides of the
origin are handled inside the per-cell hypothesis. -/
lemma Barrier.band (m : ℕ → ℕ) (B d n : ℕ) (endIdx : ℕ)
    (cell : ∀ t, B ≤ t → Barrier G x v
      (fun j => j ≤ endIdx ∧ t*d ≤ m j ∧ m j < (t+1)*d) E) :
    Barrier G x v (fun j => j ≤ endIdx ∧ B*d ≤ m j ∧ m j < (B+n)*d) (n*E) := by
  induction n with
  | zero => exact Barrier.empty (by simp) (by simp)
  | succ n ih =>
    apply (ih.union (cell (B+n) (by omega))).mono
    · intro j hj
      rw [← Nat.add_assoc] at hj
      by_cases h : m j < (B+n)*d
      · exact Or.inl ⟨hj.1,hj.2.1,h⟩
      · exact Or.inr ⟨hj.1,le_of_not_gt h,hj.2.2⟩
    · push_cast
      exact le_of_eq (by ring)

end PathPrinting.Locality
