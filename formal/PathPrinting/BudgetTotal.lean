module

public import PathPrinting.BudgetTen

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten
open Locality SimpleGraph GraphFlow

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {n : ℕ}
  {p o : G.Walk s t} {c : V → ℝ} {β γ U η a N : ℝ}
  {S : Finset (Span o.length)} {Y : Span o.length → Fin 10 → ℝ}

theorem Room.coefficient (h : Room n N a U γ η) :
    potential N (fun i => Real.sqrt (16*U*overlap n U (theta N a i/16) γ)) ≤
      10*Real.sqrt (16*U*(2602*U/((a/16)*γ^2))) * N^451 := by
  have hn : 0 < N := zero_lt_one.trans_le h.size
  have hu : 0 < U := zero_lt_one.trans_le h.reach
  have ha := h.base
  have hg := h.gamma
  have hc : 0 ≤ 16*U*(2602*U/((a/16)*γ^2)) := by positivity
  have hterm (i : Fin 10) :
      factor N i * Real.sqrt (16*U*overlap n U (theta N a i/16) γ) ≤
        Real.sqrt (16*U*(2602*U/((a/16)*γ^2))) * N^451 := by
    have hb := overlap_bound h.size hu h.base h.gamma h.log i
    have hp : N^(2*(50*i.val)+1+(90-10*i.val)) ≤ N^902 := by
      apply pow_le_pow_right₀ h.size
      have hi := i.isLt
      omega
    have hs : (factor N i * Real.sqrt (16*U*overlap n U (theta N a i/16) γ))^2 ≤
        (Real.sqrt (16*U*(2602*U/((a/16)*γ^2))) * N^451)^2 := by
      have ho : 0 ≤ 16*U*overlap n U (theta N a i/16) γ := by
        have ht := (h.precision i).1
        unfold overlap
        positivity
      rw [mul_pow, Real.sq_sqrt ho, mul_pow, Real.sq_sqrt hc]
      calc
        factor N i ^ 2 * (16 * U * overlap n U (theta N a i / 16) γ) ≤
            factor N i ^ 2 * (16 * U * ((2602*U/((a/16)*γ^2))*N*N^(90-10*i.val))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)
        _ = (16*U*(2602*U/((a/16)*γ^2))) * N^(2*(50*i.val)+1+(90-10*i.val)) := by
          unfold factor
          rw [pow_add, pow_add, pow_one, pow_mul]
          ring
        _ ≤ (16*U*(2602*U/((a/16)*γ^2))) * N^902 := mul_le_mul_of_nonneg_left hp hc
        _ = (16*U*(2602*U/((a/16)*γ^2))) * (N^451)^2 := by rw [← pow_mul]
    exact le_of_sq_le_sq hs (by positivity)
  unfold potential
  calc
    _ ≤ ∑ _i : Fin 10, Real.sqrt (16*U*(2602*U/((a/16)*γ^2))) * N^451 := Finset.sum_le_sum (by intro i _; exact hterm i)
    _ = _ := by simp; ring

theorem global_budget (h : Room (Fintype.card V) N a U γ η)
    (hP : p.IsPath) (hb : 0 < β) (hp : DeletionCount p β)
    (hg : γ ≤ β/(32+33*β)) (ho : o.length = G.dist s t) (hc : ∀ v, 0 ≤ c v)
    (hs : Separate S)
    (hy : ∀ I ∈ S, Readings G c (o.getVert I.left) (o.getVert I.right) I.len U N a (Y I)) :
    (∑ I ∈ S, potential N (Y I)) ≤
      10*Real.sqrt (16*U*(2602*U/((a/16)*γ^2))) * N^451 *
        Real.sqrt (o.length*OnePin.mass (Slots.cut G s c)) := by
  exact (total h hP hb hp hg ho hc hs hy).trans
    (mul_le_mul_of_nonneg_right h.coefficient (Real.sqrt_nonneg _))

end PathPrinting.Electrical.Ten

