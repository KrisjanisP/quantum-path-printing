module

public import PathPrinting.PayLog
public import PathPrinting.PayRate

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Balls Slots Paid Ten Scheme

theorem Ten.Public.compile {R : Rules} {g n : ℕ} {β α : ℝ} (h : Public R g n β α)
    {V I : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : V → ℕ)
    (s t : V) (slots : List I) (read : Fetch V I) :
    ∃ r : TimedWriter G c I, (driver R g n).Implements G c s t slots read n r := by
  have hp : 0 < (driver R g n).A.P.shots :=
    (h.window.precise h.fixed.fit le_rfl 1).1.count
  obtain ⟨r,hw,he⟩ := (driver R g n).timed hp (h.units_bound 0 0 1) G c slots s t read
  exact ⟨r,hw,he (1/256)⟩

/-- No distance, volume bound or hidden witness is needed to choose
the timed recipe. Supported executions charge both walk powers and
fair endpoint bits. The graph and capacities are fixed before the
recipe; postprocessing is still a mathematical function. -/
def TimedRuns (R : Rules) (g n : ℕ) (β α : ℝ) :=
  ∀ {V I : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : V → ℕ) (s t : V) (slots : List I) (read : Fetch V I), Fintype.card V = n →
    let C := driver R g n
    ∃ r : TimedWriter G c I, C.Implements G c s t slots read n r ∧
      ∀ K M, Observer.Covered (C.ledger r n K M) (ceiling n K M) ∧
        ∀ p : G.Walk s t, p.IsPath → DeletionCount p β → Capacity G c →
          let W := OnePin.mass (cut G s (weight c))
          W ≤ M → M ≤ 2*(n:ℝ)^2 → G.dist s t ≤ K → Represents G read → (∀ i, i ∈ slots) →
          p.length = G.dist s t ∧ C.Reports r n K M s t W α

theorem Ten.Public.timed_runs {R : Rules} {g n : ℕ} {β α : ℝ} (h : Public R g n β α) :
    TimedRuns R g n β α := by
  intro V I _ _ G c s t slots read hn C
  obtain ⟨r,hr⟩ := h.compile G c s t slots read
  refine ⟨r,hr,?_⟩
  intro K M
  obtain ⟨hb,hs⟩ := h.runs 0 0 1 G c s t slots read K M hn
  refine ⟨hr.covered ?_,?_⟩
  · rw [hr.law]
    exact hb.stretch _
  intro p hp hd hc W hw hm hk ha hi
  obtain ⟨he,hz⟩ := hs p hp hd hc hw hm hk ha hi
  exact ⟨he,hr.reports hz⟩

/-- A walk-power and fair-bit bound for the recursive printer,
with pre-request checks through the entire tree of dry calls. -/
theorem electrical_timed {β α : ℝ} (hb : 0 < β) (hu : β ≤ 1) (ha : 0 ≤ α) :
    ∃ (R : Rules) (g n₀ : ℕ), ∀ n ≥ n₀, Public R g n β α ∧ TimedRuns R g n β α := by
  obtain ⟨R,g,n₀,h₀⟩ := eventually_public hb hu ha
  exact ⟨R,g,n₀,fun n hn => ⟨h₀ n hn,(h₀ n hn).timed_runs⟩⟩

end PathPrinting.Electrical
