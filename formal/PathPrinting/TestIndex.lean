module

public import PathPrinting.PrintRates

@[expose] public section
namespace PathPrinting.Deferred
open Filter Topology

/-- Local computation may take arbitrarily long. For each fixed oracle
and target, require eventual success at every level strictly below 2/3.
The approximants need not reach 2/3 or even converge. -/
def Approaches {I A R : Type} (p : ℕ → (I → A) → PMF R) (o : I → A) (w : R) : Prop :=
  ∀ a : ℝ, a < 2/3 → ∀ᶠ j in atTop, a ≤ (p j o w).toReal

theorem Approaches.bound {I A R : Type} {p : ℕ → (I → A) → PMF R} {o : I → A} {w : R}
    (h : Approaches p o w) {k : ℕ → ℕ} (hk : StrictMono k) {f : ℕ → ℝ} {a : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hle : ∀ j, (p (k j) o w).toReal ≤ f j) :
    2/3 ≤ a := by
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  apply ge_of_tendsto hf
  exact (hk.tendsto_atTop.eventually (h b hb)).mono fun j hj => hj.trans (hle j)

/-- The oracle-independent instrument, all spaces and the alphabet
may vary with a local timeout. The query bound T is common. -/
inductive Measured {I A V : Type} [Fintype I] (T : ℕ) :
    ((I → A) → PMF (List V)) → Prop where
  | byPress {H B C : Type} [Fintype B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (p : Press I A H B C V) : Measured T (p.stream T)

end PathPrinting.Deferred

namespace PathPrinting.Hidden
open Physical

/-- The finite set used in the compactness argument includes every
simple path word and many that are not paths. -/
abbrev Words (n : ℕ) := {w : List (Fin n) // w.Nodup}

def sanitize {n : ℕ} (w : List (Fin n)) : Words n :=
  if h : w.Nodup then ⟨w,h⟩ else ⟨[],by simp⟩

theorem sanitize_eq {n : ℕ} (w : Words n) : sanitize w.val = w := by
  simp [sanitize,w.property]

/-- Embed finite degree codes in the unbounded natural-number summand
of the query model. Values outside this image never occur on the promise. -/
def restore {I F : Type} (x : I → Fin 4 ⊕ F) (i : I) : ℕ ⊕ F :=
  Sum.map Fin.val id (x i)

abbrev ListTests (n : ℕ) := Request n 2 → Fin 4 ⊕ Option (Fin n)
abbrev SlotTests (n D : ℕ) := Request n (width D) → Fin 4 ⊕ Option (Fin n × Fin (2^width D))
abbrev MatrixTests (n : ℕ) := Fin n × Fin n → Word 1

end PathPrinting.Hidden
