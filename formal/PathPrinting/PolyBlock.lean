module

public import PathPrinting.BlockError

@[expose] public section
noncomputable section
namespace PathPrinting.Comparison

open Slots Schedule
variable {I : Type} [Fintype I] {u J r n C S : ℕ}

private theorem square_room (u : ℕ) (hu : 20 ≤ u) : u*u+2 ≤ 2^u := by
  induction u,hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    rw [pow_succ]
    nlinarith

theorem poly_precision (hu : 20 ≤ u) (hr : r ≤ u) (hj : J ≤ 2^(C*u)) :
    precisionStages J (r*u) ≤ (C+1)*u ∧ precisionBits J (r*u) ≤ (r+C+2)*u := by
  have hr' : r*u+2 ≤ 2^u :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right u hr) 2).trans (square_room _ hu)
  have hk : precisionStages J (r*u) ≤ (C+1)*u := by
    apply Nat.clog_le_of_le_pow
    apply (Nat.mul_le_mul hj hr').trans
    rw [← pow_add,show C*u+u = (C+1)*u by ring]
  refine ⟨hk,?_⟩
  rw [precisionBits]
  simp only [add_mul, one_mul] at hk ⊢
  omega

theorem poly_basis (hu : 20 ≤ u) (hr : r ≤ u) (hj : J ≤ 2^(C*u))
    (hi : Fintype.card I ≤ 2^(S*u)) :
    let b := precisionBits J (r*u)
    let k := precisionStages J (r*u)
    Nonempty (Ancillas b k × I ↪ (Fin ((r+2*C+S+3)*u) → Bool)) := by
  obtain ⟨hk,hb⟩ := poly_precision hu hr hj
  apply Function.Embedding.nonempty_of_card_le
  simp only [Ancillas,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  apply (Nat.mul_le_mul_left _ hi).trans
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  simp only [add_mul, one_mul, Nat.mul_assoc] at hk hb ⊢
  omega

/-- Inverse-polynomial precision is a separate choice of parameters.
For fixed r the basis width is logarithmic in n. The same compressed
operator works on all complex slot inputs, without postselection. -/
theorem polynomial_block [Nonempty I]
    (U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) (hu : ∀ v, ‖U v‖ = ‖v‖)
    (hn : 2 ≤ n) (hl : 20 ≤ Nat.clog 2 n) (hr : r ≤ Nat.clog 2 n)
    (hJ : 2 ≤ J) (hj : J ≤ 2^(C*Nat.clog 2 n))
    (hi : Fintype.card I ≤ 2^(S*Nat.clog 2 n)) :
    let u := Nat.clog 2 n
    let a := r*u
    let b := precisionBits J a
    let k := precisionStages J a
    let z := 1-1/(J:ℝ)
    ∃ e : Ancillas b k × I ↪ (Fin ((r+2*C+S+3)*u) → Bool),
      (∀ x, zeroBlock U b k z x = takeZero e (paddedCircuit e z U hu (putZero e x))) ∧
      ‖zeroBlock U b k z - idealBlock U z‖ ≤ 1/(n:ℝ)^r ∧
      (∀ i < k, GridFits b J i) ∧
      byThreshold b (integerThreshold b J) U k = circuit b z U k ∧
      steps J a < 2*(J*(a+2)) := by
  obtain ⟨e⟩ := poly_basis hl hr hj hi
  let a := r*Nat.clog 2 n
  obtain ⟨hgrid,he⟩ := integer_layers J a hJ U
  refine ⟨e,zeroBlock_spec U hu e _,(zeroBlock_error U hu J a hJ).trans ?_,
    hgrid,he,steps_lt J a hJ⟩
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  apply one_div_le_one_div_of_le (pow_pos hn' r)
  have hp := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) n) r
  rw [← pow_mul,Nat.mul_comm] at hp
  exact_mod_cast hp

/-- The original numerical specialization, for an arbitrary isometry. -/
theorem forest_block [Nonempty I]
    (U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) (hu : ∀ v, ‖U v‖ = ‖v‖)
    (hn : 2 ≤ n) (hl : 20 ≤ Nat.clog 2 n) (hr : r ≤ Nat.clog 2 n)
    (hJ : 2 ≤ J) (hj : J ≤ 2^(31*Nat.clog 2 n))
    (hi : Fintype.card I ≤ 2^(27*Nat.clog 2 n)) :
    let u := Nat.clog 2 n
    let a := r*u
    let b := precisionBits J a
    let k := precisionStages J a
    let z := 1-1/(J:ℝ)
    ∃ e : Ancillas b k × I ↪ (Fin ((r+92)*u) → Bool),
      (∀ x, zeroBlock U b k z x = takeZero e (paddedCircuit e z U hu (putZero e x))) ∧
      ‖zeroBlock U b k z - idealBlock U z‖ ≤ 1/(n:ℝ)^r ∧
      (∀ i < k, GridFits b J i) ∧
      byThreshold b (integerThreshold b J) U k = circuit b z U k ∧
      steps J a < 2*(J*(a+2)) := by
  simpa only [show ∀ r : ℕ, r+2*31+27+3 = r+92 from by intro r; omega] using
    (polynomial_block U hu hn hl hr hJ hj hi)

end PathPrinting.Comparison
