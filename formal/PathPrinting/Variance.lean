module

public import PathPrinting.PermutationWalk
public import PathPrinting.Shears

@[expose] public section
noncomputable section

namespace PathPrinting.SeedWalk

open scoped BigOperators
open PathPrinting.BadWalk

variable {S : Type} [Fintype S] (m : Coin → Equiv.Perm S)
  (v : EuclideanSpace ℝ S)

theorem loss_bound (a b : Coin) :
    (∑ x, (v (m a x) - v (m b x))^2) ≤
      64 * (‖v‖^2 - ‖transition m v‖^2) := by
  classical
  let t := transition m v
  have hmean (x : S) : 16 * t x = ∑ d : Coin, v (m d x) := by
    simp only [t, transition_apply, avg]
    have hc : Fintype.card Coin = 16 := by simp [Coin]
    rw [hc]
    ring
  have hvariance (x : S) :
      (∑ d : Coin, (v (m d x) - t x)^2) =
        (∑ d : Coin, (v (m d x))^2) - 16 * (t x)^2 := by
    have he : ∀ d : Coin, (v (m d x) - t x)^2 =
        (v (m d x))^2 - 2 * t x * v (m d x) + (t x)^2 := by
      intro d
      ring
    simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : Fintype.card Coin = 16 := by simp [Coin]
    rw [hc]
    push_cast
    rw [← hmean x]
    ring
  have hp (x : S) :
      (v (m a x) - v (m b x))^2 ≤
        4 * ∑ d : Coin, (v (m d x) - t x)^2 := by
    have ha := Finset.single_le_sum
      (s := Finset.univ) (f := fun d : Coin => (v (m d x) - t x)^2)
      (fun d _ => sq_nonneg _) (Finset.mem_univ a)
    have hb := Finset.single_le_sum
      (s := Finset.univ) (f := fun d : Coin => (v (m d x) - t x)^2)
      (fun d _ => sq_nonneg _) (Finset.mem_univ b)
    nlinarith [sq_nonneg (v (m a x) + v (m b x) - 2 * t x)]
  have hs : (∑ x, ∑ d : Coin, (v (m d x) - t x)^2) =
      16 * (‖v‖^2 - ‖t‖^2) := by
    simp_rw [hvariance]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    have he (d : Coin) : (∑ x, (v (m d x))^2) = ∑ x, (v x)^2 :=
      Equiv.sum_comp (m d) (fun x => (v x)^2)
    simp_rw [he]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hc : Fintype.card Coin = 16 := by simp [Coin]
    rw [hc]
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    push_cast
    ring
  calc
    _ ≤ ∑ x, 4 * ∑ d : Coin, (v (m d x) - t x)^2 :=
      Finset.sum_le_sum (fun x _ => hp x)
    _ = _ := by rw [← Finset.mul_sum, hs]; dsimp [t]; ring

end PathPrinting.SeedWalk
