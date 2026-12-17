module

public import PathPrinting.Traversal
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace PathPrinting.Tables

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x y z : V}

/-- A reachable intermediate vertex gives the usual distance lower bound. -/
theorem distance_le_via (h : G.Reachable x z) :
    G.dist x y ≤ G.dist x z + G.dist z y :=
  h.dist_triangle_left y

/-- Splitting a shortest walk at a vertex on it realizes equality. -/
theorem distance_eq_via_support (p : G.Walk x y)
    (hp : p.length = G.dist x y) (hz : z ∈ p.support) :
    G.dist x y = G.dist x z + G.dist z y := by
  classical
  have hsplit : (p.takeUntil z hz).length + (p.dropUntil z hz).length = p.length := by
    rw [← Walk.length_append, Walk.take_spec]
  have hl := SimpleGraph.dist_le (p.takeUntil z hz)
  have hr := SimpleGraph.dist_le (p.dropUntil z hz)
  have ht := distance_le_via (G := G) (x := x) (y := y) (z := z)
    ⟨p.takeUntil z hz⟩
  omega

/-- Min-plus distance identity for a finite set with a shortest-walk witness.
All candidates must be reachable on both sides: natural-valued `dist` is zero
for disconnected pairs. -/
theorem min_plus (Z : Finset V) (hne : Z.Nonempty)
    (hreach : ∀ z ∈ Z, G.Reachable x z ∧ G.Reachable z y)
    (p : G.Walk x y) (hp : p.length = G.dist x y)
    (w : V) (hwZ : w ∈ Z) (hwp : w ∈ p.support) :
    G.dist x y = Z.inf' hne (fun z => G.dist x z + G.dist z y) := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro z hz
    exact distance_le_via (hreach z hz).1
  · calc
      _ ≤ G.dist x w + G.dist w y := Finset.inf'_le _ hwZ
      _ = G.dist x y := (distance_eq_via_support p hp hwp).symm

/-- Any minimizing intermediate vertex and any two shortest walks through it
produce a shortest simple walk. -/
theorem minimizer_append (Z : Finset V) (hne : Z.Nonempty)
    (hmin : G.dist x y = Z.inf' hne (fun z => G.dist x z + G.dist z y))
    (_hz : z ∈ Z)
    (hzmin : G.dist x z + G.dist z y = Z.inf' hne (fun z => G.dist x z + G.dist z y))
    (a : G.Walk x z) (b : G.Walk z y)
    (ha : a.length = G.dist x z) (hb : b.length = G.dist z y) :
    (a.append b).length = G.dist x y ∧ (a.append b).IsPath := by
  have hlen : (a.append b).length = G.dist x y := by
    rw [Walk.length_append, ha, hb, hzmin, ← hmin]
  exact ⟨hlen, (a.append b).isPath_of_length_eq_dist hlen⟩

/-- Two pointwise-correct tables merge to the correct distance. A minimizing
entry yields shortest walks whose concatenation can be printed by any plan,
without repeating the junction. This is a specification, not a table algorithm. -/
theorem merge_tables (X Y Z : Finset V) (hne : Z.Nonempty)
    (left right : V → V → Nat)
    (hl : ∀ x ∈ X, ∀ z ∈ Z, left x z = G.dist x z)
    (hr : ∀ z ∈ Z, ∀ y ∈ Y, right z y = G.dist z y)
    (hreach : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z,
      G.Reachable x z ∧ G.Reachable z y)
    (hmeets : ∀ x ∈ X, ∀ y ∈ Y, ∃ (p : G.Walk x y),
      p.length = G.dist x y ∧ ∃ z ∈ Z, z ∈ p.support) :
    ∀ x ∈ X, ∀ y ∈ Y,
      G.dist x y = Z.inf' hne (fun z => left x z + right z y) ∧
      ∃ (z : V) (_ : z ∈ Z) (a : G.Walk x z) (b : G.Walk z y),
        left x z + right z y = Z.inf' hne (fun z => left x z + right z y) ∧
        a.length = G.dist x z ∧ b.length = G.dist z y ∧
        (a.append b).length = G.dist x y ∧ (a.append b).support.Nodup ∧
        ∀ plan : Traversal.Plan (a.append b),
          Traversal.Runs (2 * plan.height + 1) plan.cost
            (.plan plan :: [], [x]) ([], (a.append b).support) := by
  intro x hx y hy
  obtain ⟨p, hp, w, hwZ, hwp⟩ := hmeets x hx y hy
  have hm := min_plus Z hne (hreach x hx y hy) p hp w hwZ hwp
  have heq : Z.inf' hne (fun z => left x z + right z y) =
      Z.inf' hne (fun z => G.dist x z + G.dist z y) := by
    apply le_antisymm
    · apply Finset.le_inf' hne
      intro z hz
      calc
        _ ≤ left x z + right z y := Finset.inf'_le _ hz
        _ = G.dist x z + G.dist z y := by rw [hl x hx z hz, hr z hz y hy]
    · apply Finset.le_inf' hne
      intro z hz
      calc
        _ ≤ G.dist x z + G.dist z y := Finset.inf'_le _ hz
        _ = left x z + right z y := by rw [hl x hx z hz, hr z hz y hy]
  refine ⟨hm.trans heq.symm, ?_⟩
  obtain ⟨z, hz, hzmin⟩ := Finset.exists_mem_eq_inf' hne (fun z => left x z + right z y)
  obtain ⟨a, ha⟩ := (hreach x hx y hy z hz).1.exists_walk_length_eq_dist
  obtain ⟨b, hb⟩ := (hreach x hx y hy z hz).2.exists_walk_length_eq_dist
  have hmin : G.dist x z + G.dist z y =
      Z.inf' hne (fun z => G.dist x z + G.dist z y) := by
    rw [← hl x hx z hz, ← hr z hz y hy, ← hzmin, heq]
  have hab := minimizer_append Z hne hm hz hmin a b ha hb
  refine ⟨z, hz, a, b, hzmin.symm, ha, hb, hab.1, ?_, ?_⟩
  · exact (Walk.isPath_def _).mp hab.2
  · intro plan
    exact (Traversal.execute_path plan hab.2).1

end PathPrinting.Tables
