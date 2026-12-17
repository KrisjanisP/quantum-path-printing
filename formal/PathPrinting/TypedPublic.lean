module

public import PathPrinting.OffsetSupply

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Physical Ten Spool

variable {R : Rules} {g n : ℕ} {β α : ℝ}

/-- The default distance cap is n. The itemized projection adds the
wired comparison and the filter allowance to timer writes, flips, raw
XORs and register permutations. Recipes are fixed-instance data. -/
def QueryRuns (h : Public R g n β α) (q : Circuits R n) :=
  ∀ {V A : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D l r u : ℕ}, Fintype.card V = n → 0 < D → D ≤ n → (∀ v, Forest.ports G v ≤ D) →
    ∀ (P : Ports G (portWidth D)) (s t : V) (a : Fetch V (Fin (2^portWidth D))),
    Numbering G a P.atPort → ∀ (label : V ↪ Word u) (B : Adapter V A (portWidth D) r l)
      (O : A → Word r), B.Supplies O P → QueryAccess h q P s t a label B O

theorem Ten.Public.query_runs (h : Public R g n β α) (q : Circuits R n) :
    QueryRuns h q := by
  intro V A _ _ G D l r u hn hD hDn hc P s t a ha label B O hb
  obtain ⟨hp,hl,hi⟩ := portWidth_spec hD
  exact h.query_access q hn hp (hi.trans (Nat.mul_le_mul_left 2 hDn))
    (fun v => (hc v).trans hl) P s t ha label hb

theorem electrical_query (hb : 0 < β) (hu : β ≤ 1) (ha : 0 ≤ α) :
    ∃ (R : Rules) (g n₀ : ℕ), ∀ n ≥ n₀, ∃ h : Public R g n β α,
      QueryRuns h (circuits R n) := by
  obtain ⟨R,g,n₀,h₀⟩ := eventually_public hb hu ha
  exact ⟨R,g,n₀,fun n hn => ⟨h₀ n hn,(h₀ n hn).query_runs _⟩⟩

end PathPrinting.Electrical
