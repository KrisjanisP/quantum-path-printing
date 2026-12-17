module

public import PathPrinting.RailPath

@[expose] public section
namespace PathPrinting.Hidden.Rail.Chart
open Parity

variable {r q b n K : ℕ} {hk : K < n} (c : Chart hk r q)

/-- Select the unique ordered path on promised inputs and leave the
answer unconstrained elsewhere. The strategy never receives this selection. -/
theorem solves {ok : Board r q b → List (Fin n) → Prop}
    (h : ∀ x w, Full x w → ∃ p : (c.display x).Walk (first hk) (last hk),
      p.IsPath ∧ ok x p.support) :
    ∃ answer, Reveals answer ∧ ∀ x w, Full x w → ok x (answer x) := by
  classical
  have aux (x : Board r q b) :
      ∃ z, ∀ w, Full x w → ok x z ∧ ∀ i, c.f (rail i 0 0) ∈ z ↔ i = w := by
    by_cases he : ∃ w, Full x w
    · obtain ⟨w,hw⟩ := he
      obtain ⟨p,hp,ho⟩ := h x w hw
      exact ⟨p.support,fun _ hx => ⟨ho,(c.forced hx p hp).2⟩⟩
    · exact ⟨[],fun w hw => (he ⟨w,hw⟩).elim⟩
  choose answer ha using aux
  refine ⟨answer,?_,fun x w hw => (ha x w hw).1⟩
  intro x y i j hi hj hne he
  have hmem := ((ha x i hi).2 i).mpr rfl
  rw [he] at hmem
  exact hne (((ha y j hj).2 i).mp hmem)

end PathPrinting.Hidden.Rail.Chart
