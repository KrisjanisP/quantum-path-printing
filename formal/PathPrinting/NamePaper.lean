module

public import PathPrinting.NameModels

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Ten Spool Board Beam

/-- Fixed parameters precede every graph, port order and oracle. The
receipt charges the operations in `Beam.total`; unpriced controller and
gate work are separate from this bound. -/
theorem electrical_numbered {β α : ℝ} (hb : 0 < β) (ha : 0 ≤ α) :
    ∃ (e g k u n₀ : ℕ) (R : Rules), (1/2:ℝ)^e ≤ β ∧
      ∃ ht : (Tuning.ofPowers e g k).Models R, ∀ n ≥ n₀, ∃ h : Public R g n ((1/2:ℝ)^e) α,
        let a := Tuning.ofPowers e g k
        let N := size n
        a.numbers g u n = Tuning.installed R g n ∧
        a.crossBits (N^200) (5*N) + 2 ≤ a.fixedBits + 2852*N ∧
        NumberedRuns h ht β := by
  obtain ⟨e,g,k,n₀,R,he,ht,h⟩ := rational_public hb ha
  refine ⟨e,g,k,R.confidence,n₀,R,he,ht,fun n hn =>
    ⟨h n hn,ht.numbers (h n hn),?_,(h n hn).numbered_runs ht he⟩⟩
  exact Tuning.crossBits_le _ _ (Nat.one_le_pow _ _ (by decide))

end PathPrinting.Electrical
