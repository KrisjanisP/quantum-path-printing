module

public import PathPrinting.InspectLocal

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection.Chart
open Kruskal Electrical SimpleGraph Balls Paid
variable {V : Type} [Fintype V] [DecidableEq V] {D E G T : SimpleGraph V} {c : V → ℕ}
    {z : Chart V} {P : Settings} {n : ℕ} {a b : V} {A : ℝ} {w : ℕ → V → ℝ}

/-- Structural conditions on the selected walk, including every
possible remainder. None of the response probabilities enter here. -/
structure Bands (z : Chart V) (n : ℕ) (p : T.Walk a b) : Prop where
  simple : p.IsPath
  zero : z.cut 0 = 0
  mono : Monotone z.cut
  top : ∀ e ∈ p.edges, z.key e < z.cut n
  pos : ∀ j, 1 ≤ z.size j
  pieces : ∀ j < n, ∀ ⦃x y⦄ (q : T.Walk x y), q.IsSubwalk p →
    (∀ e ∈ q.edges, z.key e < z.cut (j+1)) →
    q.length ≤ z.size j ∧ high z.key (z.cut j) q ≤ z.budget

def Lit (z : Chart V) (P : Settings) (c : V → ℕ) (D : SimpleGraph V)
    (n : ℕ) (p : T.Walk a b) (w : ℕ → V → ℝ) : Prop :=
  (∀ i v, 0 ≤ w i v) ∧ ∀ j < n, ∀ ⦃x y⦄ (q : T.Walk x y), q.IsSubwalk p →
    (∀ e ∈ q.edges, z.key e < z.cut (j+1)) → Shade P c D (z.size j) q (w j x)

def prices (z : Chart V) (w : ℕ → V → ℝ) (i : ℕ) (x : V) := z.price (w i x)

def errors (z : Chart V) (P : Settings) (_ : ℕ) (_ : V) := z.price P.batchRisk

def risk (z : Chart V) (P : Settings) (n N : ℕ) :=
  (n:ℝ)*N*((z.budget:ℝ)*(z.budget*z.price P.batchRisk+z.price P.batchRisk))

omit [Fintype V] [DecidableEq V] in
theorem risk_nonneg (z : Chart V) (n N : ℕ) (h : Precision P) : 0 ≤ z.risk P n N := by
  have := batch_nonneg h
  unfold risk price
  positivity

variable {p : (tree E z.key).Walk a b}

theorem certify (hb : z.Bands n p) (hl : z.Lit P c D n p w) (hP : Precision P)
    (hc : Capacity G c) (hd : D ≤ G) (he : E ≤ D) (hθ : 2*P.θ < 1/24)
    (hz : Fits E z.key z.d z.decode) :
    Along (z.gauge P c D E) n p (z.prices w) (z.errors P) ∧
      Exams (z.gauge P c D E) D n p (z.prices w) (z.errors P) := by
  have checks (j) (hj : j < n) {x y} (q : (tree E z.key).Walk x y) (hq : q.IsSubwalk p)
      (ht : ∀ e ∈ q.edges, z.key e < z.cut (j+1)) :=
    local_checks (hl.2 j hj q hq ht) hP hc hd he hθ hz (Walk.isPath_of_isSubwalk hq hb.simple)
      (hb.pos j) (hb.pieces j hj q hq ht).1
  refine ⟨⟨hb.simple,hb.zero,hb.mono,hb.top,?_,?_,?_⟩,?_⟩
  · exact fun i v => (hl.1 i v).trans (z.price_ge (hl.1 i v))
  · have := batch_nonneg hP
    exact fun _ _ => this.trans (z.price_ge this)
  · exact fun j hj _ _ q hq ht => ⟨(hb.pieces j hj q hq ht).2,(checks j hj q hq ht).1⟩
  · exact fun j hj _ _ q hq ht => (checks j hj q hq ht).2

/-- Only the charges at actual piece starts are summed. A different
weight function may be justified for every realized simple route. -/
def Bill (z : Chart V) (P : Settings) (c : V → ℕ) (D E : SimpleGraph V)
    (n : ℕ) (p : (tree E z.key).Walk a b) (A : ℝ) :=
  ∃ w, z.Lit P c D n p w ∧ (z.gauge P c D E).due (z.prices w) n p ≤ A

theorem error_le (hp : p.IsPath) (hP : Precision P) (D : SimpleGraph V) (c : V → ℕ) (n : ℕ) :
    (z.gauge P c D E).due (z.errors P) n p ≤ z.risk P n (Fintype.card V) := by
  have hr := (batch_nonneg hP).trans (z.price_ge (batch_nonneg hP))
  refine (Gauge.due_le hp hr).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact_mod_cast (show 1+p.length ≤ Fintype.card V by have := hp.length_lt; omega)

end PathPrinting.Blocks.Inspection.Chart
