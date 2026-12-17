module

public import PathPrinting.BadWalk
public import PathPrinting.Uniform

@[expose] public section
noncomputable section
namespace PathPrinting.SeedWalk

open BadWalk
open scoped RealInnerProductSpace
variable {S D : Type} [Fintype S] [Fintype D] [Nonempty S] [Nonempty D]

/-- Every label is counted, even if several labels act by the same permutation. -/
def transition (move : D → Equiv.Perm S) :
    EuclideanSpace ℝ S →ₗ[ℝ] EuclideanSpace ℝ S where
  toFun v := WithLp.toLp 2 (fun x => avg (fun d => v (move d x)))
  map_add' v w := by
    ext x
    simp [avg, Finset.sum_add_distrib, add_div]
  map_smul' c v := by
    ext x
    simp [avg, ← Finset.mul_sum,mul_div_assoc]

variable (move : D → Equiv.Perm S)

omit [Fintype S] [Nonempty S] [Nonempty D] in
lemma transition_apply (v : EuclideanSpace ℝ S) (x : S) :
    transition move v x = avg (fun d => v (move d x)) := rfl

omit [Fintype S] [Nonempty S] in
lemma transition_const (c : ℝ) :
    transition move (WithLp.toLp 2 (fun _ => c)) = WithLp.toLp 2 (fun _ => c) := by
  ext x
  exact avg_const _

omit [Nonempty S] in
lemma transition_sum (v : EuclideanSpace ℝ S) :
    (∑ x, transition move v x) = ∑ x, v x := by
  simp only [transition_apply, avg, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have h (d : D) : (∑ x, v (move d x)) = ∑ x, v x := Equiv.sum_comp (move d) v
  simp only [h]
  exact avg_const _

omit [Nonempty S] in
lemma transition_mixes (ρ : ℝ)
    (gap : ∀ v, ⟪uniform, v⟫ = 0 → ‖transition move v‖ ≤ ρ * ‖v‖) :
    Expander.Mixes (transition move) uniform ρ := by
  refine ⟨transition_const _ _,?_,gap⟩
  intro v
  simp only [PiLp.inner_apply,RCLike.inner_apply,starRingEnd_apply,star_trivial,
    uniform,← Finset.sum_mul,transition_sum]

omit [Nonempty S] in
lemma iterate_sum (n : ℕ) (v : EuclideanSpace ℝ S) :
    (∑ x, (transition move ^ n) v x) = ∑ x, v x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,transition_sum,ih]

def replay : (n : ℕ) → (Fin n → D) → Equiv.Perm S
  | 0, _ => Equiv.refl _
  | n+1, w => (move (w 0)).trans (replay n (Fin.tail w))

omit [Fintype S] [Nonempty S] in
theorem replay_transition (n : ℕ) :
    transition (replay move n) = transition move ^ n := by
  induction n with
  | zero =>
    apply LinearMap.ext
    intro v
    ext x
    rw [transition_apply,pow_zero]
    exact avg_const (A := Fin 0 → D) (v x)
  | succ n ih =>
    apply LinearMap.ext
    intro v
    ext x
    rw [transition_apply,avg_cons,pow_succ',mul_apply_eq_comp,← ih,transition_apply]
    simp only [transition_apply,replay,Fin.cons_zero,Fin.tail_cons,Equiv.trans_apply]

end PathPrinting.SeedWalk
