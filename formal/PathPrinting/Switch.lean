module

public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PathPrinting.Switch

open scoped Pointwise

/-- Shifted version of the manuscript interval `{q, ..., 2q}`. -/
def J (q : ℕ) : Finset ℕ := Finset.range (q + 1)

/-- Number of ordered pairs of ordered pairs with equal sums. -/
def S (q : ℕ) : ℕ := Finset.addEnergy (J q) (J q)

def equalPairs (q : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((J q ×ˢ J q) ×ˢ (J q ×ˢ J q)).filter
    (fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2)

/-- The shifted arm proposals, whose coordinates sum to `2q`. -/
def arms (q : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((J q ×ˢ J q) ×ˢ (J q ×ˢ J q)).filter
    (fun x => x.1.1 + x.1.2 + x.2.1 + x.2.2 = 2*q)

lemma equalPairs_card (q : ℕ) : (equalPairs q).card = S q := by
  exact (Finset.addEnergy_eq_card_filter (J q) (J q)).symm

lemma counting_bound (q : ℕ) : (q+1)^4 ≤ (2*q+1) * S q := by
  have h := Finset.card_sq_le_card_mul_addEnergy (J q) (J q) (Finset.range (2*q+1))
  have he : ((J q ×ˢ J q).filter (fun xy => xy.1 + xy.2 ∈ Finset.range (2*q+1))) = J q ×ˢ J q := by
    apply Finset.filter_eq_self.mpr
    intro x hx
    simp only [Finset.mem_product, J, Finset.mem_range] at hx
    simp only [Finset.mem_range]
    omega
  rw [he] at h
  simp only [Finset.card_product, J, Finset.card_range] at h
  unfold S J
  convert h using 1; ring

/-- Reflecting the last two coordinates is an involutive bijection. -/
lemma arms_card (q : ℕ) : (arms q).card = S q := by
  rw [← equalPairs_card]
  apply Finset.card_bij (fun x _ => (x.1, (q-x.2.1, q-x.2.2)))
  · intro x hx
    simp only [arms, equalPairs, Finset.mem_filter, Finset.mem_product, J, Finset.mem_range] at hx ⊢
    omega
  · intro a ha b hb hab
    simp only [arms, Finset.mem_filter, Finset.mem_product, J, Finset.mem_range] at ha hb
    simp only [Prod.mk.injEq] at hab
    rcases a with ⟨⟨a₁,a₂⟩,⟨a₃,a₄⟩⟩
    rcases b with ⟨⟨b₁,b₂⟩,⟨b₃,b₄⟩⟩
    simp only [Prod.mk.injEq] at hab ⊢
    dsimp at *
    omega
  · intro x hx
    simp only [equalPairs, Finset.mem_filter, Finset.mem_product, J, Finset.mem_range] at hx
    refine ⟨(x.1, (q-x.2.1, q-x.2.2)), ?_, ?_⟩
    · simp only [arms, Finset.mem_filter, Finset.mem_product, J, Finset.mem_range]
      omega
    · rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
      simp only [Prod.mk.injEq] at hx ⊢
      constructor; · trivial
      constructor <;> omega

lemma acceptance_bound (q : ℕ) :
    ((2*q+1)*(q+1)^2)*(2*q+1)^4 ≤ 64*(S q)*(q+1)^4 := by
  have h := counting_bound q
  have hm : 2*q+1 ≤ 2*(q+1) := by omega
  have hp : (2*q+1)^4 ≤ (2*(q+1))^4 := Nat.pow_le_pow_left hm _
  have hmul := Nat.mul_le_mul_left ((2*q+1)*(q+1)^2) hp
  have hmul2 := Nat.mul_le_mul_left (16*(q+1)^6) h
  nlinarith [hmul, hmul2]

end PathPrinting.Switch
