module

public import PathPrinting.PathEnergy

@[expose] public section

noncomputable section

namespace PathPrinting.Locality

open scoped BigOperators
open SimpleGraph PathEnergy

variable {V ι : Type*} [Fintype V]

theorem excess_energy (G : SimpleGraph V) (s : Finset ι) (hs : s.Nonempty)
    (f : ι → V → ℝ) (C : ℝ) (d : V → ℝ)
    (hd : ∀ v, d v = max 0 ((∑ i ∈ s, f i v) - C) / (s.card : ℝ)) :
    (∑ i ∈ s, energy G (fun v => f i v - d v)) +
      (s.card : ℝ) * energy G d ≤ ∑ i ∈ s, energy G (f i) := by
  classical
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hedge (u v : V) :
      (s.card : ℝ) * (d u - d v)^2 ≤
        ((∑ i ∈ s, f i u) - ∑ i ∈ s, f i v) * (d u - d v) := by
    let x := (∑ i ∈ s, f i u) - C
    let y := (∑ i ∈ s, f i v) - C
    have hp : (max 0 x - max 0 y)^2 ≤ (x-y) * (max 0 x - max 0 y) := by
      rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
      · simp [max_eq_left hx, max_eq_left hy]
      · rw [max_eq_left hx, max_eq_right hy]; nlinarith [sq_nonneg y]
      · rw [max_eq_right hx, max_eq_left hy]; nlinarith [sq_nonneg x]
      · rw [max_eq_right hx, max_eq_right hy]; exact le_of_eq (by ring)
    have he : (s.card : ℝ) * (d u - d v) = max 0 x - max 0 y := by
      rw [hd u, hd v]
      dsimp [x, y]
      field_simp
    have hx : x - y = (∑ i ∈ s, f i u) - ∑ i ∈ s, f i v := by dsimp [x, y]; ring
    rw [hx, ← he] at hp
    nlinarith
  unfold energy
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  induction e using Sym2.ind with | _ u v =>
    simp only [dropSq_mk]
    have hb := hedge u v
    rw [← Finset.sum_sub_distrib] at hb
    have hsum : (∑ i ∈ s, ((f i u - d u) - (f i v - d v))^2) =
        (∑ i ∈ s, (f i u - f i v)^2) -
          2 * (∑ i ∈ s, (f i u - f i v)) * (d u - d v) +
          (s.card : ℝ) * (d u - d v)^2 := by
      calc
        _ = ∑ i ∈ s, ((f i u - f i v)^2 -
            2 * (f i u - f i v) * (d u - d v) + (d u - d v)^2) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            ← Finset.sum_mul, ← Finset.mul_sum]
          simp only [nsmul_eq_mul]
    rw [hsum]
    nlinarith

end PathPrinting.Locality
