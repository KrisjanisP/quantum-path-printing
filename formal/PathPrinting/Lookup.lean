module

public import PathPrinting.Replay
public import PathPrinting.LabelFamily

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.Search

open SimpleGraph Hash Direction MeasureTheory

variable {V : Type} [Fintype V] {K : SimpleGraph V} (Q : Search K) {r L : ℕ}

def lookupTask (f : V ↪ Bits r) (τ : Fin L → Seed r) (a : Code r L)
    (_ : Unit) : LabelTask V r :=
  ⟨K, Q.root, byRank f, {y | (bucketAt f Q.c (τ a.pos) a.exponent y).val = a.index}⟩

def ReadOK (f : V ↪ Bits r) (τ : Fin L → Seed r) (a : Code r L)
    (n : ℕ) (e : Q.Reports Unit r) :=
  Q.LabelsReady (Q.lookupTask f τ a) n e ∧ TagLookup f K Q.c τ a Q.root (Q.result e ())

theorem lookup_failure (hQ : Q.Valid) (f : V ↪ Bits r) (τ : Fin L → Seed r)
    (a : Code r L) (δ : ℝ) (hδ : 0 < δ) :
    let n := Q.labelTrials Unit r δ
    (Q.labelLaw (Q.lookupTask f τ a)).real
      {ω | ¬ Q.ReadOK f τ a n (Confidence.estimate n ω)} ≤ δ := by
  classical
  apply (measureReal_mono ?_).trans (Q.labels hQ (Q.lookupTask f τ a) (by
    intro i
    exact ⟨le_rfl, Reachable.rfl⟩) δ hδ)
  intro ω hbad hready
  apply hbad
  refine ⟨hready, ?_⟩
  obtain ⟨k, h1, h2, h3, h4, h5⟩ := hready ()
  exact h4

end PathPrinting.Forest.Search
