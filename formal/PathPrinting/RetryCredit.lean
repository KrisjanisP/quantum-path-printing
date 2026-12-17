module

public import PathPrinting.TickCredit

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe.Retry

variable {V A S : Type} (R : Retry V A S) (φ : S → ℕ)

def credit : R.State → ℕ
  | (i, none) => 4*i.val
  | (i, some (_, w, _, s)) => 4*i.val + (if w then 0 else 2) + φ s

theorem credit_draw (i : ℕ) (hi : i ≤ R.count) :
    R.credit φ (R.draw i) = 4*i := by
  simp [credit, draw, counter_val hi]

variable [Fintype A] [Nonempty A]

theorem step_credit (hstart : φ R.start ≤ 1)
    (h : ∀ a w, Amortized (R.pass a w) φ) :
    Amortized R.step (R.credit φ) := by
  rintro ⟨i, _ | ⟨a,b,j,s⟩⟩ v y w hy
  · cases hi : i.val with
    | zero => simp [step, hi, Paid.ret] at hy
    | succ n =>
      have hn : n ≤ R.count := by have := i.isLt; omega
      simp only [step, hi, Paid.seq] at hy
      obtain ⟨⟨a,k⟩,_,hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
      obtain ⟨⟨z,l⟩,hz,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      simp only [Paid.send] at hz
      obtain ⟨⟨live,m⟩,_,he'⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      simp only [Prod.mk.injEq] at he he'
      rcases he with ⟨rfl,rfl⟩
      rcases he' with ⟨he',rfl⟩
      cases live <;> simp [beginPass] at he'
      all_goals rcases he' with ⟨rfl,rfl⟩
      all_goals simp [busy, draw, credit, counter_val hn, hi]; omega
  · have hi : i.val ≤ R.count := Nat.le_of_lt_succ i.isLt
    cases hj : j.val with
    | zero =>
      simp only [step, hj, Paid.ret] at hy
      simp only [PMF.mem_support_pure_iff] at hy
      cases b <;> simp [finish, draw] at hy
      rcases hy with ⟨⟨rfl,rfl⟩,rfl⟩
      simp [credit, counter_val hi]
      omega
    | succ n =>
      simp only [step, hj, Paid.send] at hy
      obtain ⟨⟨z,k⟩,hz,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      cases z with
      | inl ok =>
        cases b <;> cases ok <;> simp [advance, finish, busy, draw] at he
        all_goals rcases he with ⟨⟨rfl,rfl⟩,rfl⟩
        all_goals simp [credit, counter_val hi]; omega
      | inr p =>
        rcases p with ⟨out,t⟩
        have hh := h a b s out t k hz
        simp only [advance, Prod.mk.injEq, Sum.inr.injEq] at he
        rcases he with ⟨⟨rfl,rfl⟩,rfl⟩
        simp [busy, credit, counter_val hi]
        omega

end PathPrinting.Scribe.Retry
