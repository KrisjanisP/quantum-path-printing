module

public import PathPrinting.Threshold
public import PathPrinting.Window
public import PathPrinting.HashTail
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash
variable {V : Type} {G : SimpleGraph V}

/-- Parameters for the cut hierarchy. The route is a proof-side object.
Only the hash labels, thresholds and position list enter the edge filter. -/
structure CutPlan (G : SimpleGraph V) where
  source : V
  target : V
  route : G.Walk source target
  r : ℕ
  N : ℕ
  L : ℕ
  m : ℕ
  h : ℕ → ℕ
  label : Sym2 V ↪ Bits r
  rank : Bits r ≃ Fin (2^r)

namespace CutPlan
variable (Q : CutPlan G)

def H (i : ℕ) := Q.N^6 * Q.h i
def bucket (i : ℕ) := threshold Q.rank (Q.h i)
def labels (A : Finset (Sym2 V)) := A.map Q.label
def segment {x y : V} (p : G.Walk x y) : Finset (Bits Q.r) := by
  classical
  exact Q.labels p.edges.toFinset

structure Valid : Prop where
  forest : G.IsAcyclic
  path : Q.route.IsPath
  bits : 0 < Q.r
  base : 2 ≤ Q.N
  positions : 0 < Q.L
  depth : 2 * Q.m ≤ Q.N^3
  divides : ∀ i ≤ Q.m, Q.h i ∣ 2^Q.r
  descent : ∀ i < Q.m, Q.h i ≤ Q.N * Q.h (i+1)
  initial : 16 * Q.L * Q.route.length ≤ Q.h 0

lemma h_pos (hQ : Q.Valid) (i : ℕ) (hi : i ≤ Q.m) : 0 < Q.h i :=
  Nat.pos_of_dvd_of_pos (hQ.divides i hi) (by positivity)

lemma rate_eq (hQ : Q.Valid) (i : ℕ) (hi : i ≤ Q.m) :
    hitRate (Q.bucket i) = 1/(Q.h i : ℝ) :=
  threshold_rate _ _ (hQ.divides i hi)

lemma segment_card {x y : V} (p : G.Walk x y) (hp : p.IsPath) :
    (Q.segment p).card = p.length := by
  classical
  rw [segment,labels,Finset.card_map,List.toFinset_card_of_nodup hp.isTrail.edges_nodup]
  simp

abbrev Seeds := Fin Q.L → Seed Q.r

def hit (σ : Q.Seeds) (i : ℕ) (j : Fin Q.L) (e : Sym2 V) : Prop :=
  hash (σ j) (Q.label e) ∈ Q.bucket i

def cuts (σ : Q.Seeds) (i : ℕ) (D : Finset (Fin Q.L)) : Set (Sym2 V) :=
  {e | ∃ j ∉ D, Q.hit σ i j e}

def rootOK (σ : Q.Seeds) :=
  (G.deleteEdges (Q.cuts σ 0 ∅)).Reachable Q.source Q.target

/-- The first disabling decisions on this descent are combined with
the entire disabled set inherited along this same branch. -/
def disable (σ : Q.Seeds) (i : ℕ) {x y : V} (p : G.Walk x y)
    (D : Finset (Fin Q.L)) : Finset (Fin Q.L) := by
  classical
  exact D ∪ Finset.univ.filter fun j =>
    (Q.N:ℝ)^16 < hits (Q.segment p) (Q.bucket (i+1)) (σ j)

lemma mem_hit {x y : V} (p : G.Walk x y) (σ : Q.Seeds) (i : ℕ) (j : Fin Q.L) :
    0 < hits (Q.segment p) (Q.bucket i) (σ j) ↔ ∃ e ∈ p.edges, Q.hit σ i j e := by
  classical
  simp [hits,Finset.card_pos,Finset.Nonempty,segment,labels,hit]

lemma root_iff (hQ : Q.Valid) (σ : Q.Seeds) : ¬ Q.rootOK σ ↔
    ∃ j, σ j ∈ excess (Q.segment Q.route) (Q.bucket 0) 0 := by
  classical
  rw [rootOK, reachable_deleteEdges_iff_path_avoids hQ.forest _ hQ.path]
  simp only [excess,Finset.mem_filter,Finset.mem_univ,true_and,Q.mem_hit,cuts,
    Set.mem_ofPred_eq, Finset.notMem_empty]
  grind

/-- All chains obtained by taking a surviving subinterval at each cut.
No maximality or advance knowledge of future intervals is needed. -/
inductive Piece (σ : Q.Seeds) :
    ℕ → Finset (Fin Q.L) → Set (Sym2 V) → {x y : V} → G.Walk x y → Prop where
  | root (hs : Q.rootOK σ) : Piece σ 0 ∅ (Q.cuts σ 0 ∅) Q.route
  | child {i : ℕ} {D : Finset (Fin Q.L)} {S : Set (Sym2 V)}
      {x y a b : V} {p : G.Walk x y} {w : G.Walk a b}
      (prev : Piece σ i D S p) (hi : i < Q.m) (sub : w.IsSubwalk p)
      (inside : (G.deleteEdges (S ∪ Q.cuts σ (i+1) (Q.disable σ i p D))).Reachable a b) :
      Piece σ (i+1) (Q.disable σ i p D) (S ∪ Q.cuts σ (i+1) (Q.disable σ i p D)) w

def Safe (σ : Q.Seeds) : Prop :=
  ∀ ⦃i D S x y⦄ (p : G.Walk x y), Q.Piece σ i D S p →
    2 * D.card < Q.L ∧ p.length < Q.H i ∧
      ∀ a b, (G.deleteEdges S).Reachable a b → (G.deleteEdges S).dist a b < Q.H i

end CutPlan
end PathPrinting.Forest
