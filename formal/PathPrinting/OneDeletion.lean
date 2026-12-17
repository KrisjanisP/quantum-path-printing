module

public import PathPrinting.Bypass
public import PathPrinting.Existence

@[expose] public section

noncomputable section
namespace PathPrinting.Flow
open scoped BigOperators
variable {V E : Type*} [Fintype E]

/-- An avoiding terminal flow and a forward unit flow provide a bypass witness. -/
lemma exists_deleted_bypass {G : Net V E} {x y : V} {e : E} {t z : E → ℝ}
    (ht : UnitFlow G x y t) (hte : t e = 1)
    (hz : UnitFlow G x y z) (hze : z e = 0) :
    ∃ g u, Deleted G (G.tail e) (G.head e) e g u := by
  classical
  let w : E → ℝ := fun i => (if i = e then 1 else 0) - t i + z i
  have hw : UnitFlow G (G.tail e) (G.head e) w := by
    intro p
    change (∑ i, ((if i = e then 1 else 0) - t i + z i) * grad G p i) = _
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ht p, hz p]
    simp [grad]
  have hwe : w e = 0 := by simp [w, hte, hze]
  obtain ⟨g, hg, hge, u, hu⟩ := exists_electric_deleted e hw hwe
  exact ⟨g, u, hg, hge, hu⟩

/-- All finite-deletion conclusions, expressed in terms of actual flow energies. -/
structure OneDeletionFinite (G : Net V E) (x y : V) (t : E → ℝ) (e : E)
    (f : E → ℝ) (p : V → ℝ) (g : E → ℝ) (u : V → ℝ) : Prop where
  bypass_deleted : Deleted G (G.tail e) (G.head e) e g u
  rerouted_deleted : Deleted G x y e (reroute f e g) (fun v => p v + f e * u v)
  increment : energy (reroute f e g) - energy f = (1 + energy g) * (f e)^2
  drop : grad G (fun v => p v + f e * u v) e = (1 + energy g) * f e
  increment_drop : energy (reroute f e g) - energy f =
    f e * grad G (fun v => p v + f e * u v) e
  positive_increment_bound : 0 < energy (reroute f e g) - energy f →
    (1 - 1 / f e)^2 ≤ (energy t - energy f) / (energy (reroute f e g) - energy f)
  bypass_lower : 1 / (1 + energy g) ≤ energy t - energy f
  bypass_upper : 1 + energy g ≤ energy (reroute f e g) + energy t
  marked_bound : Mark G x y t e → energy t - energy f ≤ 1 + energy g
  mark_iff : Mark G x y t e ↔ energy t ≤ energy (reroute f e g)

theorem one_deletion_finite {G : Net V E} {x y : V} {e : E} {f g t : E → ℝ} {p u : V → ℝ}
    (hf : UnitFlow G x y f) (hfp : f = grad G p)
    (hg : Deleted G (G.tail e) (G.head e) e g u)
    (ht : UnitFlow G x y t) (hte : t e = 1)
    (hternary : ∀ i, t i = 0 ∨ t i = 1 ∨ t i = -1) :
    OneDeletionFinite G x y t e f p g u := by
  have hd := reroute_deleted hf hfp hg
  refine ⟨hg, hd, ?_, reroute_drop hfp hg, ?_, ?_, bypass_lower hf hfp hg ht hte,
    bypass_upper hf hfp hg ht hte hternary, marked_bypass_upper hf hfp hg, ?_⟩
  · rw [reroute_energy hf hfp hg]; ring
  · exact (reroute_drop_identity hf hfp hg).symm
  · exact reroute_drop_bound hf hfp hg ht hte
  · constructor
    · intro hm
      exact hm _ hd.1 hd.2.1
    · intro hm z hz hze
      have hr := deleted_residual hd hz hze
      have hn := energy_nonneg (fun i => z i - reroute f e g i)
      linarith

/-- One-deletion theorem: either deletion disconnects the terminals, or an
    electric bypass and all finite-energy identities exist. -/
theorem one_deletion {G : Net V E} {x y : V} {e : E} {t : E → ℝ}
    (ht : UnitFlow G x y t) (hte : t e = 1)
    (hternary : ∀ i, t i = 0 ∨ t i = 1 ∨ t i = -1) :
    ∃ f p, Electric G x y f ∧ f = grad G p ∧
      (Mark G x y t e → 1 / 2 ≤ f e) ∧
      ((¬ ∃ z, UnitFlow G x y z ∧ z e = 0) ∧ f e = 1 ∧ Mark G x y t e ∨
        ∃ g u, OneDeletionFinite G x y t e f p g u) := by
  classical
  obtain ⟨f, hf⟩ := exists_electric ht
  obtain ⟨p, hp⟩ := hf.2
  refine ⟨f, p, hf, hp, marked_current ht hte hf, ?_⟩
  by_cases h : ∃ z, UnitFlow G x y z ∧ z e = 0
  · obtain ⟨z, hz, hze⟩ := h
    obtain ⟨g, u, hg⟩ := exists_deleted_bypass ht hte hz hze
    exact Or.inr ⟨g, u, one_deletion_finite hf.1 hp hg ht hte hternary⟩
  · left
    refine ⟨h, bridge_current hf.1 ht hte ?_, ?_⟩
    · intro z hz hze
      exact h ⟨z, hz, hze⟩
    · intro z hz hze
      exact (h ⟨z, hz, hze⟩).elim
