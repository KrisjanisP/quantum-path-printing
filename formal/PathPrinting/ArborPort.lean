module

public import PathPrinting.ArborLaw
public import PathPrinting.ArborWide
public import PathPrinting.PhysicalFilters
public import PathPrinting.ArborBatch
public import PathPrinting.ArborPadding

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open SeedWalk SimpleGraph Schedule Terminal

/-- A further deletion in a component: all marked edges, just one
specified pair, or neither. -/
inductive Trim (d : ℕ) (V : Type) where
  | unchanged
  | cut (m : Mark d)
  | skip (e : Sym2 V)

variable {V : Type} [Fintype V] {a : ℕ} (b : Setup V) (G : SimpleGraph V)
  (c : V → ℕ) (u : Site V a)

abbrev Extra (V : Type) [Fintype V] (a : ℕ) := Trim (rows V a) V

def field : Extra V a → SimpleGraph V
  | .unchanged => view b G u.T u.z u.A u.i
  | .cut m => (view b G u.T u.z u.A u.i).deleteEdges {e | checkMark b u m e = true}
  | .skip e => (view b G u.T u.z u.A u.i).deleteEdges {e}

def atSite (P : Sym2 V → Bool) : Search (field b G u .unchanged) :=
  (gauge b c u.T u.z).device u.i _ u.x P

/-- Only numerical dimensions and control instructions are taken from
the complete-graph search. All experiment laws use the supplied graph. -/
def spec (P : Sym2 V → Bool) : Search (⊤ : SimpleGraph V) :=
  (gauge b c u.T u.z).device u.i _ u.x P

abbrev base := spec b c u (fun _ => false)

abbrev Flag (V : Type) := Option (Search.Wire V)

/-- Addresses below the averaging loops. A reading returns a single
bit or a single unordered pair (with a null code). Seeds and unused
allowances are separate from walk experiments. -/
inductive Op (b : Setup V) (c : V → ℕ) (a : ℕ) where
  | reserve (w : ℕ)
  | draw
  | scale (i : Scales (Fintype.card V)) (j : Index (terminalIndex (Fintype.card V)))
  | root (T : ℕ) (z : Symbol V a) (j : Index (terminalIndex (Fintype.card V)))
  | pin (u : Site V a) (d : Extra V a) (x : V)
      (goal : TargetData V (names V)) (i : Index (base b c u).K)
  | pair (u : Site V a) (i : (base b c u).Clock) (j : (base b c u).Scale)
      (extra : Bool) (x y : V)
  | flag (u : Site V a) (i : (base b c u).Row)

variable {b c}

abbrev Output : Op b c a → Type
  | .reserve _ => Unit
  | .draw => Symbol V a
  | .scale .. | .root .. | .pin .. | .pair .. => Bool
  | .flag .. => Flag V

def debit : Op b c a → ℕ
  | .reserve w => w
  | .draw => 0
  | .scale _ j | .root _ _ j => steps (Schedule.tick j.1) 10
  | .pin _ _ _ _ i => steps (ComponentTest.atClock i) 11
  | .pair _ i .. => steps (longClock i) 17
  | .flag _ i => steps (longClock i.1) 17

abbrev panel (b : Setup V) (c : V → ℕ) (a : ℕ) : Menu Empty :=
  ⟨Op b c a,Output,fun _ e => Empty.elim e,debit⟩

abbrev Micro (b : Setup V) (c : V → ℕ) (a : ℕ) := Dialogue (panel b c a)

def issue (i : Op b c a) : Micro b c a (Output i) := Dialogue.request (panel b c a) i

def reserve (w : ℕ) : Micro b c a Unit := issue (.reserve w)

def goal (b : Setup V) (c : V → ℕ) (d : TargetData V (names V)) :=
  {y | TargetData.test c b.f d y = true}

def roots (b : Setup V) (G : SimpleGraph V) (T : ℕ) (z : Symbol V a) :=
  G.deleteEdges ((shape b.s T a).cuts (seeds b.e z.1) 0 ∅)

def observe : (i : Op b c a) → PMF (Output i)
  | .reserve _ => PMF.pure ()
  | .draw => (uniformCall (Symbol V a)).map Prod.fst
  | .scale i j => binaryPMF (sample G b.s b.t c (dyadic i) _ j)
      ((terminalLayout G b.s b.t c (dyadic i)).probeP_mem _ 10 _ j)
  | .root T z j => binaryPMF (sample (roots b G T z) b.s b.t c T _ j)
      ((terminalLayout (roots b G T z) b.s b.t c T).probeP_mem _ 10 _ j)
  | .pin u d x g i =>
      let Q := atSite b G c u (fun _ => false)
      let L := Q.one (field b G u d) x
      binaryPMF (ComponentTest.prob L Q.H (goal b c g) i) (ComponentTest.prob_range _ _ _ _)
  | .pair u i j h x y =>
      let Q := atSite b G c u (fun _ => false)
      binaryPMF (Q.mean (.inr (i,.inr (j,h,x,y)))) (Q.mean_range _)
  | .flag u i => ((atSite b G c u (fun _ => false)).pmf i).map (Option.map Search.wire)

def pay (i : Op b c a) := ticket (observe G i) (debit i)

theorem issue_eq (i : Op b c a) : (issue i).serve (pay G) = ticket (observe G i) (debit i) :=
  Dialogue.serve_request (q := panel b c a) (pay G) i

theorem reserve_eq (w : ℕ) :
    (reserve w : Micro b c a Unit).serve (pay G) = PMF.pure ((),w) := by
  refine (issue_eq G (.reserve w : Op b c a)).trans ?_
  simp only [observe,debit,ticket,PMF.pure_map]

theorem draw_eq :
    (issue (.draw : Op b c a)).serve (pay G) = uniformCall (Symbol V a) := by
  rw [issue_eq]
  simp only [ticket,observe,debit,uniformCall,PMF.map_comp,Function.comp_def]

end PathPrinting.Forest.Arbor
