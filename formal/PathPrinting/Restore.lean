module

public import PathPrinting.Stamps
public import PathPrinting.Scheme

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph SeedWalk
variable {V : Type} {G : SimpleGraph V} (Q : CutPlan G)

/-- Replay one edge of an ancestor filter, from the stamps on the
current branch. No route or list of components is used for this test. -/
def reject (σ : Q.Seeds) (A : Q.Stamps) (e : Sym2 V) : ℕ → Bool
  | 0 => by classical exact decide (e ∈ Q.cuts σ 0 ∅)
  | i+1 => by
    classical
    exact reject σ A e i || decide (e ∈ Q.cuts σ (i+1) (Q.marked A (i+1)))

theorem reject_iff (σ : Q.Seeds) (x : V) {i k : ℕ} (h : i ≤ k) (e : Sym2 V) :
    Q.reject σ (Q.stamps σ x k) e i = true ↔ e ∈ (Q.state σ x i).removed := by
  classical
  induction i with
  | zero => simp [reject,state]
  | succ i ih =>
    rw [reject,Bool.or_eq_true,ih (by omega),Q.marked_stamps σ x h,decide_eq_true_eq]
    rfl

theorem stamps_eq (σ : Q.Seeds) {x y : V} (i : ℕ)
    (h : (Q.graph σ x i).Reachable x y) : Q.stamps σ x i = Q.stamps σ y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [stamps,stamps,ih (h.mono (Q.graph_step σ x i)),Q.state_eq σ _ h]

/-- Returning with a different current vertex restores the same array
as starting the ancestor there. All its retained edges can be tested
even before popping the deeper entries. -/
theorem restore (σ : Q.Seeds) {x y : V} {i k : ℕ} (hi : i ≤ k)
    (h : (Q.graph σ x i).Reachable x y) :
    Q.rewind (Q.stamps σ x k) i = Q.stamps σ y i ∧
      G.deleteEdges {e | Q.reject σ (Q.stamps σ x k) e i = true} = Q.graph σ y i := by
  refine ⟨(Q.rewind_stamps σ x hi).trans (Q.stamps_eq σ i h),?_⟩
  rw [graph,← Q.state_eq σ i h]
  exact congrArg G.deleteEdges (Set.ext (Q.reject_iff σ x hi))

/-- Siblings use the same new decisions: the visible interval in the
parent, not the child entered, determines which positions overflowed. -/
theorem sibling_stamps (σ : Q.Seeds) {x y : V} (i : ℕ)
    (h : (Q.graph σ x i).Reachable x y) : Q.stamps σ x (i+1) = Q.stamps σ y (i+1) := by
  rw [stamps,stamps,Q.stamps_eq σ i h,state,state,← Q.state_eq σ i h]
  unfold update
  rw [Q.visible_congr _ h]

variable [Fintype V] {s t : V}

theorem stamp_space (p : G.Walk s t) (T a : ℕ)
    (hn : a+17 ≤ Nat.clog 2 (Fintype.card V)) (hv : (scheme p T a).Valid) :
    let n := Fintype.card V
    let Q := scheme p T a
    let bits := 3 * baseLog n
    Q.L * bits ≤ 3*(10+2*(a+7))*Nat.clog 2 n ∧
      ∀ σ x k, k ≤ Q.m → ∀ j, Q.stamps σ x k j < 2^bits := by
  let n := Fintype.card V
  let Q := scheme p T a
  have hj := baseLog_spec n (by unfold n; omega)
  constructor
  · have hb := count_bits n _ a hj.1 hj.2.2
    unfold spacing at hb
    rw [Nat.clog_pow 2 _ (by decide)] at hb
    change count n (baseLog n) a * (3 * baseLog n) ≤ 3*(10+2*(a+7))*Nat.clog 2 n
    nlinarith
  intro σ x k hk j
  have h : Q.stamps σ x k j ≤ Q.m := (Q.stamps_le σ x k j).trans hk
  have hd : 2*Q.m ≤ (2^baseLog n)^3 := hv.depth
  have hp : 0 < (2^baseLog n)^3 := by positivity
  change Q.stamps σ x k j < 2^(3*baseLog n)
  rw [Nat.mul_comm,pow_mul]
  omega

end PathPrinting.Forest.CutPlan
