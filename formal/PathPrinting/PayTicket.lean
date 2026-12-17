module

public import PathPrinting.BallTickets

@[expose] public section
noncomputable section
namespace PathPrinting
open MeasureTheory Confidence

/-- A fixed invoice for this reply law, with any unused part of the
allowance reserved by the recipe. No reply is assumed accurate. -/
def Takes (Q : Pricing) (w : ℕ) {A : Type} (p : PMF A) := Builds Q (ticket p w)

variable {Q : Pricing} {A B : Type} {p : PMF A} {w s : ℕ}

theorem Takes.pure (Q : Pricing) (w : ℕ) (a : A) : Takes Q w (PMF.pure a) := by
  simpa [Takes, ticket, PMF.pure_map] using Builds.pure Q a w

theorem Takes.ask (h : Q A p w) : Takes Q w p := Builds.ask h

theorem Takes.bind {f : A → PMF B} (h : Takes Q w p)
    (hf : ∀ a, Takes Q s (f a)) : Takes Q (w+s) (p.bind f) := by
  rw [Takes, ticket_chain]
  exact Builds.seq h hf

theorem Takes.map (h : Takes Q w p) (g : A → B) : Takes Q w (p.map g) := by
  simpa [Takes, ticket, Paid.send, PMF.map_comp, Function.comp_def] using h.send g

theorem Takes.weaken (h : Takes Q w p) (hle : w ≤ s) : Takes Q s p := by
  have hh := h.bind (fun a => Takes.pure Q (s-w) a)
  simpa [PMF.bind_pure, Nat.add_sub_of_le hle] using hh

theorem Takes.row [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (h : Takes Q w p) (n : ℕ) : Builds Q (chargedRow p.toMeasure n w) := by
  apply Builds.expand
  apply Builds.row
  simpa [Bundled, Takes] using h

end PathPrinting
