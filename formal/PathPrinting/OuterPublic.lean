module

public import PathPrinting.OuterSum
public import PathPrinting.OuterRun

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Kruskal Electrical SimpleGraph Locality Balls Paid Inspection Portal Thin.Grid

variable {n w b k : ℕ} [NeZero n]

/-- Choose the entire menu first. The timed recipes for a graph and
capacity schedule are shared by all pins and all stopping budgets. -/
def Works (z : Menu n w b) :=
  ∀ (G : SimpleGraph (Fin n)) (d : Fin n → ℕ), ∃ code : Writer n w b d G, Service z code

/-- Block printer in the paid measurement model. The successful
invoice uses the unknown distance; the caller sets only the ceiling. -/
theorem grid_printer (hn : n ≤ 2^k) (hw : w+1 ≤ 2^k) (hb : 5*(k+1) ≤ b) :
    ∃ z : Menu n w b, Works z := by
  have hr := sufficient hn hw hb
  obtain ⟨z⟩ := menu_exists hr.rules.pins hr.rules.rank
  exact ⟨z,fun G d => z.service hr d G⟩

end PathPrinting.Blocks.Outer
