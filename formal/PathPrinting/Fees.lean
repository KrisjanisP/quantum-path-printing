module

public import PathPrinting.ScanBudget
public import PathPrinting.CostTrace
public import PathPrinting.Lineage

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Direction
variable {V : Type} {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}

/-- The first-edge search towards a decoded destination runs in the
decoding domain. In the absence of a code it runs in the root. -/
def readLevel (s : Stack r L) := ((saved s).map Prod.fst).getD 0

theorem readLevel_le (s : Stack r L) : readLevel s ≤ s.length := by
  induction s with
  | nil => exact le_rfl
  | cons a s ih =>
    rcases a with ⟨_,_ | _⟩
    · exact ih.trans (Nat.le_succ _)
    · exact (latest_le s).trans (Nat.le_succ _)

def scanLimit (Q : CutPlan G) := Q.L*(Q.N^16+1) + Q.L*Q.N^16
def feeFactor (Q : CutPlan G) (L : ℕ) : ℝ :=
  (Q.scanLimit : ℝ) + 1 + (3*L+1 : ℕ) + 4 + 2*(1 + Q.L*Q.N^16 : ℕ)

lemma feeFactor_nonneg (Q : CutPlan G) (L : ℕ) : 0 ≤ Q.feeFactor L := by
  unfold feeFactor
  positivity

variable [Fintype V] (σ : Q.Seeds) (c : V → ℕ)

def baseAt (x : V) (i : ℕ) :=
  Real.sqrt ((Q.H i : ℝ) * (∑ z ∈ zone (Q.graph σ x i) x, c z : ℕ))

lemma baseAt_nonneg (x : V) (i : ℕ) : 0 ≤ baseAt σ c x i := Real.sqrt_nonneg _

lemma baseAt_move {x y : V} {i k : ℕ} (hxy : (Q.graph σ x k).Reachable x y) (hi : i ≤ k) :
    baseAt σ c x i = baseAt σ c y i := by
  have hr := hxy.mono (Q.graph_anti σ x hi)
  unfold baseAt
  rw [← Q.graph_eq σ _ hr,zone_congr hr]

def bill (x : V) (s : Stack r L) :=
  baseAt σ c x s.length + baseAt σ c x (latest s) + baseAt σ c x (readLevel s)

def fee (a : Row V r L) := Q.feeFactor L * bill σ c a.2 a.1

/-- Unspent allowances for future returns. This is a potential in the
proof, never a clock or a budget stored by the algorithm. -/
def reserve (x : V) : Stack r L → ℝ
  | [] => 0
  | a :: s => reserve x s + 2*a.remaining*bill σ c x s

namespace Calls
variable (C : Q.Calls r L)

def scansUsed (s : Stack r L) (A : Q.Stamps) (x : V) :=
  (Q.meteredPrepare x (C.finish s A x) s.length A (C.one s.length A) (C.many s.length A)).2

omit [Fintype V] in
lemma scansUsed_le (s : Stack r L) (A : Q.Stamps) (x : V) : C.scansUsed s A x ≤ Q.scanLimit :=
  Q.meteredPrepare_calls _ _ _ _ _ _

/-- Weighted component allowances per control step. On entry allow a
local estimate in addition to the preparation scans, an estimate and
3L label queries in the strict checkpoint, and two lookup/search pairs
in the decoding domain (even if `finish` and `code` do not share work).
A crossing needs one parent scan and one lookup/search pair. A leaf
and a plain pop use no such query. The units are not elementary gates. -/
def queryLoad : Q.Control r L → ℝ
  | ⟨.enter,s,A,x⟩ =>
    if s.length = Q.m then 0 else
      ((C.scansUsed s A x : ℝ)+1)*baseAt σ c x s.length +
      (3*L+1 : ℕ)*baseAt σ c x (latest s) + 4*baseAt σ c x (readLevel s)
  | ⟨.back,⟨_+2,_⟩ :: s,_,x⟩ =>
    baseAt σ c x s.length + 2*baseAt σ c x (readLevel s)
  | ⟨.back,_,_,_⟩ => 0

def totalLoad (a b : Q.Control r L) (ts : List (ℕ × V)) :=
  ((C.trace (duration a b ts) a).map (C.queryLoad σ c)).sum

end Calls
end PathPrinting.Forest.CutPlan
