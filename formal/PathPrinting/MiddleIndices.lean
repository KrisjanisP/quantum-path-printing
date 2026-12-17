module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace PathPrinting.Balls

theorem spaced_indices {i j g : ℕ} (hg : 0 < g) (hl : 12*g ≤ j-i) :
    ∃ K : Finset ℕ,
      (∀ k ∈ K, i ≤ k ∧ k ≤ j ∧ j-i ≤ 3*(k-i) ∧ j-i ≤ 3*(j-k)) ∧
      (∀ k ∈ K, ∀ k' ∈ K, k < k' → k+g ≤ k') ∧
      ((j-i : ℕ) : ℝ)/(8*(g:ℝ)) ≤ K.card := by
  let d := j-i
  let q := d/(8*g)
  let a := (d+2)/3
  let f := fun t : ℕ => i+a+t*g
  have hdiv : q*(8*g) ≤ d := Nat.div_mul_le_self d (8*g)
  have ha : d ≤ 3*a ∧ 3*a ≤ d+2 := by
    dsimp [a]
    omega
  have hij : i ≤ j := by omega
  have hinj : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have : x*g = y*g := by omega
    exact Nat.eq_of_mul_eq_mul_right hg this
  refine ⟨(Finset.range (q+1)).image f, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
    have htq : t ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
    have htg : t*g ≤ q*g := Nat.mul_le_mul_right g htq
    have hb : 8*(t*g) ≤ d := by nlinarith
    dsimp [f]
    dsimp [d] at *
    omega
  · intro k hk k' hk' hkk
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hk'
    have htt : t < t' := by
      by_contra h
      have hm := Nat.mul_le_mul_right g (Nat.le_of_not_gt h)
      dsimp [f] at hkk
      omega
    have hm := Nat.mul_le_mul_right g (show t+1 ≤ t' by omega)
    dsimp [f]
    nlinarith
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hp : (0:ℝ) < 8*(g:ℝ) := by exact_mod_cast (show 0 < 8*g by omega)
    apply (div_le_iff₀ hp).2
    have hmod := Nat.mod_lt d (show 0 < 8*g by omega)
    have heq := Nat.div_add_mod d (8*g)
    have hn : d ≤ (q+1)*(8*g) := by dsimp [q]; nlinarith
    exact_mod_cast hn

end PathPrinting.Balls
