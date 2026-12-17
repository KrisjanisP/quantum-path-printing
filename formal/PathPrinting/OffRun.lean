module

public import PathPrinting.RivalBound

@[expose] public section
namespace PathPrinting.Hidden.Tree

variable {T : ℕ} {I A R S : Type}

/-- A fixed tree and oracle determine the finite set of inspected
logical sites. Query repetitions and fixed answers can only shrink it. -/
def probes [DecidableEq S] (site : I → Option S) (O : I → A) :
    {T : ℕ} → Tree I A R T → Finset S
  | _, .stop _ => ∅
  | _, .ask i k =>
    let tail := probes site O (k (O i))
    match site i with
    | none => tail
    | some a => insert a tail

variable [DecidableEq S] (site : I → Option S) (x y : I → A)

theorem probes_card (d : Tree I A R T) : (probes site x d).card ≤ T := by
  induction d with
  | stop => simp [probes]
  | ask i k ih =>
    have h := ih (x i)
    rw [probes]
    split
    · omega
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ h)

/-- Unless a differing site is queried on the common prefix, the two runs
have the same probes and the same output. -/
theorem couple (d : Tree I A R T)
    (h : ∀ i, x i ≠ y i → ∃ a, site i = some a) :
    (d.run x = d.run y ∧ probes site x d = probes site y d) ∨
      ∃ i a, x i ≠ y i ∧ site i = some a ∧ a ∈ probes site x d ∧ a ∈ probes site y d := by
  induction d with
  | stop => exact Or.inl ⟨rfl,rfl⟩
  | ask i k ih =>
    by_cases he : x i = y i
    · simp only [run,probes,← he]
      rcases ih (x i) with ⟨hr,hp⟩ | ⟨j,a,hj,ha,hx,hy⟩
      · left
        rw [hr,hp]
        exact ⟨rfl,rfl⟩
      · right
        refine ⟨j,a,hj,ha,?_⟩
        cases site i <;> simp [hx,hy]
    · obtain ⟨a,ha⟩ := h i he
      exact Or.inr ⟨i,a,he,ha,by simp [probes,ha]⟩

end PathPrinting.Hidden.Tree
