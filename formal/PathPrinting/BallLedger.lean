module

public import PathPrinting.BallCompile

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Paid Forest

variable {V : Type} {L : Observer.Log (Option Bool × List V)}
  {p : Paid (Option Bool × List V)} {a m : ℕ}

/-- The writer may have emitted a partial output on timeout. All
three inequalities include those histories. -/
structure Ledger (L : Observer.Log (Option Bool × List V))
    (p : Paid (Option Bool × List V)) (a m : ℕ) : Prop where
  erase : L.send Prod.fst = p
  charged : Observer.Covered L m
  writes : ∀ z ∈ L.support, z.1.1.2.length ≤ 2 + a*z.2

theorem Ledger.recap (h : Ledger L p a m) {n : ℕ} (hp : Bound p n) :
    Ledger L p a n := by
  refine ⟨h.erase,fun z hz => ⟨(h.charged z hz).1,?_⟩,h.writes⟩
  rw [← h.erase] at hp
  exact hp (z.1.1,z.2) ((PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩)

theorem Ledger.meets (h : Ledger L p a m) {G : SimpleGraph V} {s t : V} {T δ : ℝ}
    (hp : Meets p (Printed G s t) T δ) :
    Meets L (fun x => Printed G s t x.1) T δ := by
  rw [← h.erase] at hp
  unfold Meets send Confidence.miss at hp
  rw [PMF.toOuterMeasure_map_apply] at hp
  exact hp

end PathPrinting.Balls
