module

public import PathPrinting.PortalTotal
public import PathPrinting.PortalPrior
public import PathPrinting.PortalSpace

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open Kruskal Electrical SimpleGraph Locality Balls Paid Inspection

variable {c : Sheet} {n : ℕ} [NeZero n]

/-- Uniform in the graph and in every eligible interval. The station
uses the measured inspection order, with fresh probes during replay. -/
def Works (z : c.Station n) : Prop :=
  c.Fits n ∧ c.H ≤ 2^c.h ∧ c.tape n ≤ 348*c.h^2 ∧
  (∀ a b : Fin n, ∀ es : List (Sym2 (Fin n)), es.length ≤ c.w →
    Nat.card {t : Table (Fin n) (c.Seed n) // SmallTable a c.H (points a b es) t} *
      Nat.card {W : Finset (Fin n) // W ⊆ points a b es} ≤
      2^(width c.w*(348*c.h^2+2*c.h+4))) ∧
  ∀ (P : Settings) (d : Fin n → ℕ) (G : SimpleGraph (Fin n)),
    (∀ x y a b, Builds (Shot G d) (solve z P d G x y a b) ∧
      Bound (solve z P d G x y a b) (cap c P d)) ∧
    ∀ (s t : Fin n) (p : G.Walk s t) D σ γ f U,
      World p P d D σ γ f → Bounded (core G s t) c.w → c.Limits n U P →
      (spread c.w c.h:ℝ) ≤ D →
      ∀ (I : Span p.length) (a b : Fin n),
        Near G (p.getVert I.left) (p.getVert I.right) c.H →
        c.H ≤ 32*(c.w+1)*I.len →
        Balanced G (p.getVert I.left) (p.getVert I.right) c.w (a,b) →
        Meets (solve z P d G (p.getVert I.left) (p.getVert I.right) a b)
          (Delivered G a b) (price c.w c.h U D P*loadAt d f I) (hazard c.w c.h P)

theorem works (z : c.Station n) (hf : c.Fits n) (hh : c.H ≤ 2^c.h) : Works z := by
  refine ⟨hf,hh,hf.cap,fun a b es he => memory a b es hf he hh,?_⟩
  intro P d G
  refine ⟨fun x y a b => solve_runs z P d G x y a b hf.binary,?_⟩
  intro s t p D σ γ f U h hw hu hD I a b hd hl hs
  exact h.portal hw I z hf hu hD hd hl hs

/-- One public sampler suffices for all portal computations at H.
The time bounds count the Shot ledger, including the calibration. -/
theorem grid_portals {w H b : ℕ} (hn : n ≤ 2^b) (hw : w+1 ≤ 2^b)
    (hh : H ≤ 2^b) (hb : BinaryHeight H) :
    ∃ z : (Sheet.publicSheet w H b).Station n, Works z := by
  have hf := Sheet.fit hn hw hh hb
  obtain ⟨z⟩ := hf.exists_station
  exact ⟨z,works z hf (Thin.Grid.grid_input hh)⟩

end PathPrinting.Blocks.Portal
