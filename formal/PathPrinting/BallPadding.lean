module

public import PathPrinting.BallUniform

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph Slots Paid Forest

variable {V : Type} [Fintype V] {b A : ℕ} {α : ℝ} {G : SimpleGraph V} {c : V → ℕ}

def padded (c : V → ℕ) (v : V) := 2*c v

theorem padded_capacity (hc : ∀ v, 1 ≤ c v) (hp : ∀ v, ports G v ≤ c v) :
    Capacity G (padded c) := by
  constructor
  · intro v
    unfold padded
    have := hc v
    omega
  · intro v
    exact (hp v).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem padded_mass (G : SimpleGraph V) (s : V) (c : V → ℕ) :
    OnePin.mass (cut G s (weight (padded c))) = 2*OnePin.mass (cut G s (weight c)) := by
  unfold weight
  rw [terminal_mass,terminal_mass]
  simp only [padded,← Finset.mul_sum,Nat.cast_mul,Nat.cast_ofNat]

/-- Logical capacities can start at one. Use the same doubled family
on all filtered graphs; the public mass bound is for the source zone. -/
theorem ball_padded (V : Type) [Fintype V] [LinearOrder V]
    (hb : 1 ≤ b) (hA : b ≤ A) (ha : 0 < α) (ha' : α ≤ 1) (M δ : ℝ) (hd : 0 < δ) :
    let N := Fintype.card V
    ∃ P : Settings, P.Ready b A α ∧ threshold b A α < 2*P.γ ∧
      P.heightCap N ≤ maxDepth A α N ∧
      ∀ (G : SimpleGraph V) (s t : V) (c : V → ℕ) (K : ℕ),
        let law := P.program G (padded c) b A α s t K (2*M)
        let C := P.coefficient b α N
        Bound law ⌈C * Real.sqrt ((K:ℝ)*(2*M))⌉₊ ∧
        ((∀ v, 1 ≤ c v) → (∀ v, ports G v ≤ c v) →
          OnePin.mass (cut G s (weight c)) ≤ M → G.dist s t ≤ K →
          (∃ p : G.Walk s t, Promise p b A α) →
          Meets law (Printed G s t) (C * Real.sqrt ((G.dist s t:ℝ)*(2*M))) δ) := by
  intro N
  obtain ⟨P,h,hγ,hm,hall⟩ := ball_power V hb hA ha ha' (2*M) δ hd
  refine ⟨P,h,hγ,hm,?_⟩
  intro G s t c K law C
  obtain ⟨hcap,hok⟩ := hall G s t (padded c) K
  exact ⟨hcap,fun hc hp hmass => hok (padded_capacity hc hp)
    ((padded_mass G s c).trans_le (mul_le_mul_of_nonneg_left hmass (by norm_num)))⟩

end PathPrinting.Balls
