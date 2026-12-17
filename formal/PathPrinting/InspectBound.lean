module

public import PathPrinting.InspectDial

@[expose] public section
noncomputable section
namespace PathPrinting
open Paid

theorem Scribe.runs {V S : Type} {step : Scribe V S} {Q : Pricing} {C : ℕ}
    (h : ∀ s, Builds Q (step s) ∧ Bound (step s) C) (k : ℕ) (s : S) :
    Builds Q (step.run k s) ∧ Bound (step.run k s) (k*C) := by
  induction k generalizing s with
  | zero =>
    rw [Scribe.run]
    exact ⟨Builds.ret _ _,ret_bound _ _⟩
  | succ k ih =>
    have hr (t : Tick V S) : Builds Q (step.respond k t) ∧ Bound (step.respond k t) (k*C) := by
      rcases t with b|⟨v,u⟩
      · exact ⟨Builds.ret _ _,ret_bound _ _⟩
      · exact ⟨(ih u).1.send _,(ih u).2.send _⟩
    rw [Scribe.run_succ,Nat.succ_mul,add_comm]
    exact ⟨(h s).1.seq fun t => (hr t).1,(h s).2.seq fun t => (hr t).2⟩

namespace Blocks.Inspection.Chart
open Kruskal Electrical SimpleGraph Balls
variable {V : Type} [Fintype V] [DecidableEq V] {D E G : SimpleGraph V} {c : V → ℕ}
    {z : Chart V} {P : Settings} {n : ℕ} {a b : V} {A : ℝ}

theorem print_runs (P : Settings) (c : V → ℕ) (D : SimpleGraph V) (he : E ≤ G)
    (hh : ∀ j, BinaryHeight (z.size j)) (n : ℕ) (a b : V) :
    let g := z.gauge P c D E
    Builds (Shot G c) (g.print n a b) ∧ Bound (g.print n a b) (g.limit n*(z.budget*z.cap P)) :=
  Scribe.runs (Gauge.replay_runs (step_runs P c D he hh)) _ _

variable {p : (tree E z.key).Walk a b}

/-- Baseline bound with a single common allowance. This pays for
every cut separately, so is useful for calibration and risk but is
not the sharp local-profile estimate. -/
theorem Bill.flat (hp : p.IsPath) (ha : 0 ≤ A) (hl : z.Lit P c D n p (fun _ _ => A)) :
    z.Bill P c D E n p
      ((n:ℝ)*(1+p.length)*((z.budget:ℝ)*(z.budget*z.price A+z.price A))) :=
  ⟨_,hl,Gauge.due_le hp (ha.trans (z.price_ge ha))⟩

end Blocks.Inspection.Chart
end PathPrinting
