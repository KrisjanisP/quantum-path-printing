module

public import PathPrinting.SharedDelivery

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Balls Slots Paid Ten Spool

/-- One explicit timetable supplies the ticks for all root deadlines.
The cap also covers inconsistent fetches and all speculative replies.
The space bound here is for the banks between successive output ticks. -/
def SharedRuns {R : Rules} {g n : ℕ} {β α : ℝ} (h : Public R g n β α) :=
  ∀ {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] (G : SimpleGraph V)
    (c : V → ℕ) (s t : V) (S : Socket G I) (a : Fetch V I), Fintype.card V = n →
    ∀ K M, Accounted (journal S c h s t a K M) (ceiling n K M) ∧
      (Fintype.card I ≤ 2^size n → K ≤ n → M ≤ 2*(n:ℝ)^2 → Fits V I R g n K M) ∧
      ∀ p : G.Walk s t, p.IsPath → DeletionCount p β → Capacity G c →
        let W := OnePin.mass (cut G s (weight c))
        W ≤ M → M ≤ 2*(n:ℝ)^2 → G.dist s t ≤ K → Numbering G a S.slot →
        p.length = G.dist s t ∧ Meets (journal S c h s t a K M)
          (fun z => Forest.Printed G s t z.1) (successPrice n (G.dist s t) W) ((n:ℝ)^(-α))

theorem Ten.Public.shared {R : Rules} {g n : ℕ} {β α : ℝ} (h : Public R g n β α) :
    SharedRuns h := by
  intro V I _ _ _ G c s t S a hn K M
  refine ⟨journal_bound S c h s t a K M,fun hi hk hm => h.banks hn hi hk hm,?_⟩
  intro p hp hd hc W hw hm hk ha
  let l := (Finset.univ : Finset I).toList
  have hl : ∀ i, i ∈ l := by simp [l]
  obtain ⟨he,hs⟩ := (h.runs 0 0 1 G c s t l a K M hn).2 p hp hd hc hw hm hk ha.represents hl
  exact ⟨he,journal_success S c h s t a K M hn ha l hl hs⟩

theorem electrical_shared {β α : ℝ} (hb : 0 < β) (hu : β ≤ 1) (ha : 0 ≤ α) :
    ∃ (R : Rules) (g n₀ : ℕ), ∀ n ≥ n₀, ∃ h : Public R g n β α, SharedRuns h := by
  obtain ⟨R,g,n₀,h₀⟩ := eventually_public hb hu ha
  exact ⟨R,g,n₀,fun n hn => ⟨h₀ n hn,(h₀ n hn).shared⟩⟩

end PathPrinting.Electrical
