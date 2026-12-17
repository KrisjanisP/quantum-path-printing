module

public import PathPrinting.SharedDelivery
public import PathPrinting.RawPrice

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Spool
open Paid

variable {V : Type} {cap : ℕ} {p : Paid ((Option Bool × List V) × ℕ × ℕ × ℕ)}
  {ok : Option Bool × List V → Prop} {T δ : ℝ}

/-- Replace the padded debit with observed powers and unit requests,
plus `u` per timer event over the entire run. -/
def counted (u : ℕ) (p : Paid ((Option Bool × List V) × ℕ × ℕ × ℕ)) :
    Paid (Option Bool × List V) :=
  p.map fun z => (z.1.1,z.1.2.2.1+z.1.2.2.2+u*z.1.2.1)

theorem Accounted.cost (h : Accounted p cap) (u : ℕ) :
    ∀ z ∈ p.support, z.1.2.2.1+z.1.2.2.2+u*z.1.2.1 ≤ u+(1+4*u)*z.2 := by
  intro z hz
  obtain ⟨he,hc,_⟩ := h z hz
  exact (Nat.add_le_add hc (Nat.mul_le_mul_left u he)).trans (by ring_nf; exact le_rfl)

theorem Accounted.hard (h : Accounted p cap) (u : ℕ) :
    Bound (counted u p) (u+(1+4*u)*cap) := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  exact (h.cost u a ha).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (h a ha).2.2) _)

theorem Accounted.reprice (h : Accounted p cap) (u : ℕ)
    (hs : Meets p (fun z => ok z.1) T δ) :
    Meets (counted u p) ok (u+(1+4*(u:ℝ))*T) δ := by
  unfold Meets counted Confidence.miss
  rw [PMF.toOuterMeasure_map_apply]
  refine le_trans (Confidence.miss_support ?_) hs
  intro z hz hg
  refine ⟨hg.1,?_⟩
  have he : ((z.1.2.2.1+z.1.2.2.2+u*z.1.2.1 : ℕ) : ℝ) ≤
      u+(1+4*(u:ℝ))*z.2 := by exact_mod_cast h.cost u z hz
  exact he.trans (add_le_add_right (mul_le_mul_of_nonneg_left hg.2 (by positivity)) _)

end PathPrinting.Electrical.Spool
