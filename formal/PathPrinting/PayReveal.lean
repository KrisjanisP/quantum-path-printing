module

public import PathPrinting.BallTickets

@[expose] public section
noncomputable section
namespace PathPrinting

variable {Q : Pricing} {A B : Type} {p : Paid A}

/-- Sum known request prices locally. This reads neither the transcript
nor any state outside the recipe. -/
def Paid.reveal (p : Paid A) : Paid (A × ℕ) := p.map fun z => (z,z.2)

theorem Builds.receipt (h : Builds Q p) : Builds Q (Paid.reveal p) := by
  obtain ⟨t,rfl⟩ := h
  induction t with
  | stop a =>
    simpa [Paid.reveal, Recipe.law, Paid.ret, PMF.pure_map] using Builds.ret Q (a,0)
  | reserve w t ih =>
    have hh := (Builds.pure Q () w).seq
      (fun _ => ih.send (fun z => (z.1, w + z.2)))
    convert hh using 1
    simp [Recipe.law, Paid.reveal, Paid.seq, Paid.send, PMF.map_comp, Function.comp_def]
  | ask μ w ok t ih =>
    have hh := (Builds.ask ok).seq
      (fun x => (ih x).send (fun z => (z.1, w + z.2)))
    convert hh using 1
    simp [Recipe.law, Paid.reveal, Paid.seq, Paid.send, ticket, PMF.map_bind,
      PMF.bind_map, PMF.map_comp, Function.comp_def]

theorem Builds.seq_support {f : A → Paid B} (h : Builds Q p)
    (hf : ∀ z ∈ p.support, Builds Q (f z.1)) : Builds Q (p.seq f) := by
  classical
  obtain ⟨z,hz⟩ := p.support_nonempty
  let g : A → Paid B := fun a => if ∃ i, (a,i) ∈ p.support then f a else f z.1
  have hg (a : A) : Builds Q (g a) := by
    unfold g
    split
    · next ha =>
      obtain ⟨i,hi⟩ := ha
      exact hf (a,i) hi
    · exact hf z hz
  have he : p.seq f = p.seq g := by
    apply Paid.seq_congr
    intro a i hi
    exact (ite_eq_left ⟨i,hi⟩).symm
  rw [he]
  exact h.seq hg

theorem Builds.reprice (h : Builds Q p) (g : A × ℕ → ℕ)
    (hg : ∀ z ∈ p.support, z.2 ≤ g z) :
    Builds Q (p.map fun z => (z.1,g z)) := by
  have hh := h.receipt.seq (fun z => Builds.pure Q z.1 (g z - z.2))
  have he : (Paid.reveal p).seq (fun z => PMF.pure (z.1, g z - z.2)) =
      p.map (fun z => (z.1,g z)) := by
    unfold Paid.reveal Paid.seq
    rw [PMF.bind_map,← PMF.bind_pure_comp]
    ext y
    simp only [PMF.bind_apply]
    apply tsum_congr
    intro z
    by_cases hz : z ∈ p.support
    · simp [PMF.pure_map, Nat.add_sub_of_le (hg z hz)]
    · have hp : p z = 0 := by simpa [PMF.mem_support_iff] using hz
      simp [hp]
  rw [he] at hh
  exact hh

end PathPrinting
