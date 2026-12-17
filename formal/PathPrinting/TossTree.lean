module

public import PathPrinting.RivalBound

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden

/-- Sample a continuation for every possible finite reply. Only the
marginals will be needed to simulate the adaptive run. -/
theorem couple_replies {B X : Type} [Fintype B] [Nonempty X] (p : B → PMF X) :
    ∃ d : PMF (B → X), ∀ b : B, d.map (fun f => f b) = p b := by
  classical
  have h (s : Finset B) : ∃ d : PMF (B → X), ∀ b ∈ s, d.map (fun f => f b) = p b := by
    induction s using Finset.induction_on with
    | empty =>
        exact ⟨PMF.pure (fun _ => Classical.choice ‹Nonempty X›), by simp⟩
    | @insert b s hb ih =>
        obtain ⟨d, hd⟩ := ih
        refine ⟨d.bind (fun f => (p b).map (fun x => Function.update f b x)), ?_⟩
        intro c hc
        rw [PMF.map_bind]
        rcases Finset.mem_insert.mp hc with rfl | hc
        · simp only [PMF.map_comp, Function.comp_def, Function.update_self, PMF.bind_const]
          exact PMF.map_id _
        · have hne : c ≠ b := fun he => hb (he ▸ hc)
          calc
            _ = d.bind (PMF.pure ∘ fun f => f c) := by
              congr 1
              funext f
              rw [PMF.map_comp]
              simp only [Function.comp_def, Function.update_of_ne hne]
              exact PMF.map_const (p b) (f c)
            _ = d.map (fun f => f c) := PMF.bind_pure_comp _ _
            _ = p c := hd c hc
  obtain ⟨d, hd⟩ := h Finset.univ
  exact ⟨d, fun b => hd b (Finset.mem_univ b)⟩

end PathPrinting.Hidden
