module

public import PathPrinting.LocalScore

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Machine
variable {I A H B C V : Type} [Fintype I] [Fintype B] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (m : Machine I A H B C V)

theorem gap_nonneg (j : ℕ) {f : Reward I H C V} (hf : ∀ z v, 0 ≤ f z v)
    (z : Option C × List V) (v : Bank I H) : 0 ≤ m.gap j f z v := by
  induction j generalizing z v with
  | zero => exact hf z v
  | succ j ih =>
    simp only [gap]
    split
    · exact hf z v
    · exact Finset.sum_nonneg fun _ _ => ih _ _

theorem boundary_nonneg (j : ℕ) (o : I → A) (w : List V) (T : ℕ)
    (z : Option C × List V) (v : Bank I H) : 0 ≤ m.boundary j o w T z v := by
  induction T generalizing z v with
  | zero => unfold boundary Press.leaf; split <;> positivity
  | succ t ih =>
    simp only [boundary]
    split
    · unfold Press.leaf; split <;> positivity
    · split
      · exact le_rfl
      · exact m.gap_nonneg j ih _ _

theorem gap_mono {j k : ℕ} (h : j ≤ k) {f g : Reward I H C V}
    (hle : ∀ z v, f z v ≤ g z v) (hg : ∀ z v, 0 ≤ g z v)
    (hf : ∀ z v {d}, z.1.bind m.instruction = some d → f z v = 0)
    (z : Option C × List V) (v : Bank I H) : m.gap j f z v ≤ m.gap k g z v := by
  induction j generalizing k z v with
  | zero =>
    cases k with
    | zero => exact hle z v
    | succ k =>
      cases he : z.1.bind m.instruction with
      | none => simpa only [gap,he] using hle z v
      | some d =>
        change f z v ≤ _
        rw [hf z v he]
        exact m.gap_nonneg _ hg z v
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [gap]
      split
      · exact hle z v
      · exact Finset.sum_le_sum fun _ _ => ih (Nat.le_of_succ_le_succ h) _ _

theorem boundary_mono {j k : ℕ} (h : j ≤ k) (o : I → A) (w : List V) (T : ℕ)
    (z : Option C × List V) (v : Bank I H) :
    m.boundary j o w T z v ≤ m.boundary k o w T z v := by
  induction T generalizing z v with
  | zero => exact le_rfl
  | succ t ih =>
    simp only [boundary]
    split
    · exact le_rfl
    · split
      · exact le_rfl
      · exact m.gap_mono h ih (m.boundary_nonneg k o w t) (m.expired j o w t) _ _

theorem success_mono (o : I → A) (w : List V) (T : ℕ) :
    Monotone fun j => m.success j o w T := by
  intro j k h
  exact m.gap_mono h (m.boundary_mono h o w T) (m.boundary_nonneg k o w T)
    (m.expired j o w T) _ _

end PathPrinting.Deferred.Machine
