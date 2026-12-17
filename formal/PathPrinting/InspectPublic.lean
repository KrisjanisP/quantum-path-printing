module

public import PathPrinting.InspectRange
public import PathPrinting.InspectRisk

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection.Sheet
open Kruskal Electrical SimpleGraph Balls Paid
variable {c : Sheet} {n M U : ℕ} [NeZero n] {C : Dial (Fin n)} {G D : SimpleGraph (Fin n)}
    {a b x y : Fin n} {S : Set (Fin n)} {es : List (Sym2 (Fin n))}
    {T : ℝ} {g : Fin n → ℝ}

def rate (c : Sheet) (U : ℕ) (C : Dial (Fin n)) (g : Fin n → ℝ) :=
  tariff c.w c.h U C.P*Real.sqrt (c.H*OnePin.normSq (weight C.c) g)

/-- Numerical conditions are public and separate from the profile.
The profile certifies the charge but is not an input to inspection. -/
structure Limits (c : Sheet) (n U : ℕ) (P : Settings) : Prop where
  wide : 512 ≤ (U:ℝ)*P.θ
  precise : samples c.w c.h n P.clocks*P.η ≤ 1/(2:ℝ)^(20*c.h)

theorem Station.verified (s : c.Station n) (h : c.Setup C G D x y a b M T)
    (hs : Block (core G x y) S) (ha : a ∈ S) (hb : b ∈ S)
    (hp : Peel G S es) (hd : D = G.deleteEdges {f | f ∈ es})
    (hh : c.Limits n U C.P) (hg : Canopy G C.P C.c c.L g)
    (ho : ∀ v, ClockReuse.Ball G a v c.L → g v = 1) :
    Meets (s.inspect C D a b) (s.Valid C D a b G S es (c.rate U C g))
      (c.cost n T (c.rate U C g)) (2/2^c.h) := by
  obtain ⟨hη,hδ⟩ := h.fits.errors h.clock.precision hh.precise
  have hl := h.fits.invoice_le h.clock.precision U (OnePin.norm_nonneg _ g (weight_nonneg C.c))
  exact Station.accurate h hs ha hb hp hd
    ((s.budget h hs ha hb hg ho hh.wide).mono hl) hη hδ

/-- One order sampler for every graph, deletion history and pair
at a given public scale. The fresh replay has its own cost and risk. -/
def Works (s : c.Station n) : Prop :=
  c.Fits n ∧ c.tape n ≤ 348*c.h^2 ∧ Fintype.card (c.Seed n) ≤ 2^(348*c.h^2) ∧
  c.L ≤ lengthFactor c.w c.h*c.H ∧
  ∀ (C : Dial (Fin n)) (G D : SimpleGraph (Fin n)) (a b : Fin n), D ≤ G →
    (Builds (Shot G C.c) (s.inspect C D a b) ∧ Bound (s.inspect C D a b) (c.inspectCap C)) ∧
    (∀ z, Builds (Shot G C.c) (s.print C D a b z) ∧
      Bound (s.print C D a b z) (c.printCap n C.P)) ∧
    ∀ x y M T S es U g, c.Setup C G D x y a b M T → Block (core G x y) S →
      a ∈ S → b ∈ S → Peel G S es → D = G.deleteEdges {f | f ∈ es} →
      c.Limits n U C.P → Canopy G C.P C.c c.L g →
      (∀ v, ClockReuse.Ball G a v c.L → g v = 1) →
      Meets (s.inspect C D a b) (s.Valid C D a b G S es (c.rate U C g))
        (c.cost n T (c.rate U C g)) (2/2^c.h)

theorem Station.works (s : c.Station n) (h : c.Fits n) : Works s := by
  refine ⟨h,h.cap,h.seed,h.length,?_⟩
  intro C G D a b hd
  refine ⟨s.runs C hd h.binary a b,s.print_runs C hd a b,?_⟩
  intro x y M T S es U g he
  exact s.verified he

theorem grid_inspection {w H b : ℕ} (hn : n ≤ 2^b) (hw : w+1 ≤ 2^b)
    (hh : H ≤ 2^b) (hb : BinaryHeight H) :
    ∃ s : (publicSheet w H b).Station n, Works s := by
  have hf := fit hn hw hh hb
  obtain ⟨s⟩ := hf.exists_station
  exact ⟨s,s.works hf⟩

end PathPrinting.Blocks.Inspection.Sheet
