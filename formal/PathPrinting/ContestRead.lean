module

public import PathPrinting.ContestCheck
public import PathPrinting.ContestCall
public import PathPrinting.ContestBackup

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Paid

/-- A backup controller is supplied with its own filter and terminals.
It never sees the two membership bits, the witness, or the pre-deletion
distance. The verifier has its own independently reset state. -/
structure Runner (V I S : Type) where
  writer : SimpleGraph V → Fetch V I → Scribe (Arrow V I) S
  start : SimpleGraph V → V → V → S
  fuel : ℕ
  fee : ℕ

namespace Runner
variable {V I S : Type} [DecidableEq V] {D : SimpleGraph V} {x y : V}
  {read : Fetch V I} {w : D.Walk x y} {n m : ℕ} {ζ δ μ : ℝ} {r : Runner V I S}

def remove (read : Fetch V I) (k : Sym2 V) :=
  filteredFetch read (fun a => decide (a ≠ k))

def attempt (r : Runner V I S) (D : SimpleGraph V) (read : Fetch V I) (x y : V)
    (n m : ℕ) : Backup D := fun e f k =>
  let F := D.deleteEdges {k.val}
  let a := remove read k.val
  dry (r.writer F a) r.fuel (r.start F x y) m r.fee a x y e.val f.val n

def Finishes (r : Runner V I S) (F : SimpleGraph V) (read : Fetch V I)
    (x y : V) (d m : ℕ) (δ : ℝ) :=
  ∃ T : ℝ, T + d*(r.fee:ℝ) ≤ m ∧
    Meets ((r.writer F read).run r.fuel (r.start F x y)) (Delivered F read x y d) T δ

def Required [Fintype V] (r : Runner V I S) (D : SimpleGraph V) (read : Fetch V I)
    (x y : V) (ζ : ℝ) (m : ℕ) (δ : ℝ) :=
  ∀ k : D.edgeSet, NearEdge D x y ζ k → ¬ OnOptimum D x y k →
    r.Finishes (D.deleteEdges {k.val}) (remove read k.val) x y (D.dist x y) m δ

theorem attempt_bound (r : Runner V I S) (D : SimpleGraph V) (read : Fetch V I)
    (x y : V) (n m : ℕ) (e f k : D.edgeSet) :
    Bound (r.attempt D read x y n m e f k) m :=
  dry_bound _ _ _ _ _ _ _ _ _ _ _

theorem Required.checks [Fintype V] (h : r.Required D read x y ζ m δ) (hr : Represents D read)
    (hn : D.dist x y ≤ n) (hδ : 0 ≤ δ) : Checks D x y ζ m δ (r.attempt D read x y n m) := by
  intro e f k hk
  have hr' := hr.delete k.val
  by_cases hs : OnOptimum D x y k
  · exact dry_other hr' (D.deleteEdges_le _) hs hδ
  obtain ⟨T,ht,hgood⟩ := h k hk hs
  exact dry_required hr' (D.deleteEdges_le _) hn ht hgood

/-- Reduction of the recursive premise to same-length true calls with
small initial deficit. No guarantee is requested on any other filter. -/
theorem required_of_small [Fintype V] (hw : Witness w μ) (hl : 0 < w.length)
    (h : ∀ (k : D.edgeSet) (q : (D.deleteEdges {k.val}).Walk x y) (Z : ℝ),
      q.mapLe (D.deleteEdges_le _) = w → q.length = w.length → Witness q μ →
      IsResistance (D.deleteEdges {k.val}) x y Z → (q.length:ℝ)-Z ≤ ζ*w.length →
      r.Finishes (D.deleteEdges {k.val}) (remove read k.val) x y q.length m δ) :
    r.Required D read x y ζ m δ := by
  intro k hk hbad
  obtain ⟨q,Z,he,hlen,hq,hZ,hs⟩ := backup_witness hw hl hbad hk
  rw [← hw.1,← hlen]
  exact h k q Z he hlen hq hZ hs

end Runner
end PathPrinting.Electrical
