module

public import PathPrinting.PortSource

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Balls Slots Paid Ten

/-- The measured-port printer is compared to one timed recipe for all
budgets. The representation assumptions concern the supplied oracle
and verifier, not the unknown witness. -/
def PortRuns (R : Rules) (g n : ℕ) (β α : ℝ) :=
  ∀ {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] (G : SimpleGraph V)
    (c : V → ℕ) (s t : V) (S : Socket G I) (a : Fetch V I),
    Fintype.card V = n → Numbering G a S.slot →
    ∃ r : Spool.Writer R g n G c I, Spool.Transmits S c s t a r ∧
      ∀ K M, Observer.Covered (Spool.history r K M) (ceiling n K M) ∧
        (Fintype.card I ≤ 2^size n → K ≤ n → M ≤ 2*(n:ℝ)^2 → Spool.Fits V I R g n K M) ∧
        ∀ p : G.Walk s t, p.IsPath → DeletionCount p β → Capacity G c →
          let W := OnePin.mass (cut G s (weight c))
          W ≤ M → M ≤ 2*(n:ℝ)^2 → G.dist s t ≤ K →
          p.length = G.dist s t ∧ Spool.Delivers r K M s t W α

theorem Ten.Public.port_runs {R : Rules} {g n : ℕ} {β α : ℝ} (h : Public R g n β α) :
    PortRuns R g n β α := by
  intro V I _ _ _ G c s t S a hn ha
  obtain ⟨r,hr,hall⟩ := h.frames G c s t Finset.univ.toList a hn
  have hl : ∀ i : I, i ∈ Finset.univ.toList := by simp
  refine ⟨r,hr.transmits h ha hl,fun K M =>
    ⟨(hall K M).1,(hall K M).2.1,?_⟩⟩
  intro p hp hd hc W hw hm hk
  exact (hall K M).2.2 p hp hd hc hw hm hk ha.represents hl

theorem electrical_ports {β α : ℝ} (hb : 0 < β) (hu : β ≤ 1) (ha : 0 ≤ α) :
    ∃ (R : Rules) (g n₀ : ℕ), ∀ n ≥ n₀, Public R g n β α ∧ PortRuns R g n β α := by
  obtain ⟨R,g,n₀,h₀⟩ := eventually_public hb hu ha
  exact ⟨R,g,n₀,fun n hn => ⟨h₀ n hn,(h₀ n hn).port_runs⟩⟩

end PathPrinting.Electrical
