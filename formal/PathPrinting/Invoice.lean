module

public import PathPrinting.Query
public import PathPrinting.ReadLabel

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Schedule
variable {V I : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

lemma Strategy.map {A B : Type} {n k : ℕ} {f : Q.Computation k A}
    {c : Q.Computation k ℕ} (h : Q.Strategy n k f c) (g : A → B) :
    Q.Strategy n k (fun e ω => g (f e ω)) c := by
  have hh := Strategy.bind (Q := Q) (fun a _ _ => g a) (fun _ _ _ => 0)
    h (fun a => Strategy.pure (g a))
  simpa using hh

theorem Strategy.invoice {A : Type} {n k : ℕ} {f : Q.Computation k A}
    {c : Q.Computation k ℕ} (h : Q.Strategy n k f c) :
    ∃ d : Q.Computation k ℕ, Q.Strategy n k (fun e ω => (f e ω,d e ω)) d ∧
      ∀ e ω, d e ω ≤ c e ω := by
  induction h with
  | pure a =>
      exact ⟨_, Strategy.pure (a, 0), fun _ _ => le_rfl⟩
  | test q =>
      exact ⟨_, Strategy.map Q (Strategy.test q) (fun x => (x, n * Q.testSteps q.2)),
        fun _ _ => le_rfl⟩
  | draw r t ht =>
      exact ⟨_, Strategy.map Q (Strategy.draw r t ht)
        (fun x => (x, steps (longClock r.2.1) 17)), fun _ _ => le_rfl⟩
  | @bind A B f c g cost h hg ih ihg =>
      obtain ⟨d, hd, hdc⟩ := ih
      choose b hb hbc using ihg
      let total := fun e ω => d e ω + b (f e ω) e ω
      refine ⟨total, ?_, ?_⟩
      · have hh := Strategy.bind (Q := Q)
          (fun ap e ω => (g ap.1 e ω, ap.2 + b ap.1 e ω))
          (fun ap e ω => b ap.1 e ω) hd
          (fun ap => Strategy.map Q (hb ap.1) (fun bp => (bp.1, ap.2 + bp.2)))
        exact hh
      · intro e ω
        exact Nat.add_le_add (hdc e ω) (hbc _ e ω)
  | weaken h hle ih =>
      obtain ⟨d, hd, hdc⟩ := ih
      exact ⟨d, hd, fun e ω => (hdc e ω).trans (hle e ω)⟩

omit [Fintype V] in
theorem Reads.invoice {A : Type} {r n : ℕ} {f : Q.Reports I r → A}
    {c : Q.Reports I r → ℕ} (h : Q.Reads I r n f c) :
    ∃ d : Q.Reports I r → ℕ, Q.Reads I r n (fun e => (f e,d e)) d ∧
      ∀ e, d e ≤ c e := by
  induction h with
  | pure a =>
      exact ⟨_, Reads.pure (a, 0), fun _ => le_rfl⟩
  | test i j =>
      exact ⟨_, Reads.map Q (Reads.test i j) (fun x => (x, Q.slotPrice n j)),
        fun _ => le_rfl⟩
  | @bind A B f c g cost h hg ih ihg =>
      obtain ⟨d, hd, hdc⟩ := ih
      choose b hb hbc using ihg
      let total := fun e => d e + b (f e) e
      refine ⟨total, ?_, ?_⟩
      · have hh := Reads.bind (Q := Q)
          (fun ap e => (g ap.1 e, ap.2 + b ap.1 e))
          (fun ap e => b ap.1 e) hd
          (fun ap => Reads.map Q (hb ap.1) (fun bp => (bp.1, ap.2 + bp.2)))
        exact hh
      · intro e
        exact Nat.add_le_add (hdc e) (hbc _ e)
  | weaken h hle ih =>
      obtain ⟨d, hd, hdc⟩ := ih
      exact ⟨d, hd, fun e => (hdc e).trans (hle e)⟩

theorem Strategy.samples {A : Type} {n k : ℕ} {f : Q.Computation k A}
    {c : Q.Computation k ℕ} (h : Q.Strategy n k f c) (e : Q.Observations k)
    {ω ω' : Q.Samples} (he : ∀ r t, t < k → ω r t = ω' r t) :
    f e ω = f e ω' := by
  induction h with
  | pure => rfl
  | test => rfl
  | draw r t ht => exact he r t ht
  | bind g d h hg ih ihg =>
      dsimp only
      rw [ih]
      exact ihg _
  | weaken h hle ih => exact ih

end PathPrinting.Forest.Search
