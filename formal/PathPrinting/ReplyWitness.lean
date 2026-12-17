module

public import PathPrinting.ReplySwitch

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Answers

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {σ : Q.Seeds} {r L : ℕ} {R : Answers V r L} {f : V ↪ Bits r}
  {c : V → ℕ} {τ : Fin L → Seed r}

theorem Correct.witness {s : Stack r L} {x u v : V} {U D : ℕ}
    {a : Fin L → Replies} (h : R.Correct σ f c τ)
    (hne : latest s ≠ s.length)
    (hadj : (Q.graph σ x (latest s)).Adj u v)
    (hu : (∑ z ∈ zone (Q.graph σ x (latest s)) x, c z) ≤ U ∧
      U ≤ 1024*(∑ z ∈ zone (Q.graph σ x (latest s)) x, c z))
    (hd : (∑ z ∈ zone (Q.graph σ x s.length) x, c z) ≤ D ∧
      D ≤ 1024*(∑ z ∈ zone (Q.graph σ x s.length) x, c z))
    (ha : ∀ b, GraphReplies f c (Q.graph σ x (latest s)) x u v
      (τ b) (widthExp r (64*U)) (a b)) :
    ∃ S : Answers V r L, S.Correct σ f c τ ∧
      S.attempt σ s (Q.stamps σ x s.length) x (u,v) =
        encode (widthExp r (64*U)) U D a := by
  classical
  let S : Answers V r L := { R with
    estimate := fun k i K y =>
      if i = latest s ∧ y = x then U
      else if i = s.length ∧ y = x then D else R.estimate k i K y
    table := fun k i K y p q j =>
      if i = latest s ∧ y = x ∧ p = u ∧ q = v ∧ j = widthExp r (64*U)
      then a else R.table k i K y p q j }
  refine ⟨S, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact h.scan
    · intro k i hi y hy
      by_cases h1 : i = latest s ∧ y = x
      · rcases h1 with ⟨rfl, rfl⟩
        simpa [S] using hu
      · by_cases h2 : i = s.length ∧ y = x
        · rcases h2 with ⟨rfl, rfl⟩
          simpa [S, hne.symm] using hd
        · simpa [S, h1, h2] using h.mass k i hi y hy
    · intro k i hi y hy p q K hr he j b
      by_cases ht : i = latest s ∧ y = x ∧ p = u ∧ q = v ∧ j = widthExp r (64*U)
      · rcases ht with ⟨rfl, rfl, rfl, rfl, rfl⟩
        simpa [S] using ha b
      · simpa [S, ht] using h.replies k i hi y hy p q hr he j b
    · exact h.read
  · simp [attempt, S, Q.filterAt_eq σ x (latest_le s), hne.symm, hadj]

end PathPrinting.Forest.CutPlan.Answers
