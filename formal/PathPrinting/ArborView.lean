module

public import PathPrinting.ArborMenu

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open SimpleGraph SeedWalk CutPlan

/-- The labels and the two public seed packings precede the graph.
In particular there is no field for a walk or for a measurement law. -/
structure Setup (V : Type) [Fintype V] where
  s : V
  t : V
  f : V ↪ Hash.Bits (names V)
  e : CutPacking (Fintype.card V)
  g : TagPacking (Fintype.card V)
  decode : Option ℕ → Option V
  correct : ∀ r, decode r = unrank f r

variable {V : Type} [Fintype V] (b : Setup V) {a : ℕ}

/-- Reuse the plan's codec and thresholds. The route in this *type*
is the empty walk at the source in the empty graph. -/
def shape (s : V) (T a : ℕ) :=
  scheme (.nil : (⊥ : SimpleGraph V).Walk s s) T (a+3)

def block (T : ℕ) (z : Symbol V a) (A : Dates V a) (i : ℕ) (u : Sym2 V) : Bool :=
  (shape b.s T a).reject (seeds b.e z.1) A u i

def view (G : SimpleGraph V) (T : ℕ) (z : Symbol V a) (A : Dates V a) (i : ℕ) :=
  G.deleteEdges {u | block b T z A i u = true}

def target (G : SimpleGraph V) (u : Site V a) : Mark (rows V a) → Sym2 V → Bool
  | .escape j => outside (view b G u.T u.z u.A j)
  | .one j => (shape b.s u.T a).singleHit (seeds b.e u.z.1) (u.i+1) j
  | .batch m => (shape b.s u.T a).combinedHit (seeds b.e u.z.1) (u.i+1) m

variable {G : SimpleGraph V} (p : G.Walk b.s b.t)

def loaded (c : V → ℕ) (T : ℕ) (z : Symbol V a) :=
  ((controller p T a c b.f).reload (seeds b.e z.1) (seeds b.g z.2))

theorem block_eq (T : ℕ) (z : Symbol V a) (A : Dates V a) (i : ℕ) (u : Sym2 V) :
    block b T z A i u =
      (scheme p T (a+3)).reject (seeds b.e z.1) A u i := by
  unfold block
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [reject,ih]
    rfl

theorem view_eq (T : ℕ) (z : Symbol V a) (A : Dates V a) (i : ℕ) :
    view b G T z A i =
      (scheme p T (a+3)).filterAt (seeds b.e z.1) A i := by
  simp only [view,filterAt,block_eq b p]

/-- With an edge already in hand, the stamps alone test the new
ancestor. No adjacency query is needed. -/
theorem kept_iff (T : ℕ) (z : Symbol V a) (A : Dates V a) (i : ℕ) {x y : V}
    (h : G.Adj x y) :
    (scheme p T (a+3) |>.filterAt (seeds b.e z.1) A i).Adj x y ↔
      block b T z A i s(x,y) = false := by
  rw [← view_eq b p]
  simp [view,deleteEdges_adj,h]

end PathPrinting.Forest.Arbor
