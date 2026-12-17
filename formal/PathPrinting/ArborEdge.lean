module

public import PathPrinting.LocalReplay

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph

/-- Every successful retry comes from a checked entry of its input stream. -/
private theorem retry_output {X Y : Type*} (check : X → Option Y)
    (k : ℕ) (ω : ℕ → X) {y : Y} (h : retry check k ω = some y) :
    ∃ t < k, check (ω t) = some y := by
  induction k generalizing ω with
  | zero => simp [retry] at h
  | succ k ih =>
    cases he : check (ω 0) with
    | none =>
      simp only [retry, he] at h
      obtain ⟨t, ht, hz⟩ := ih _ h
      exact ⟨t+1, Nat.succ_lt_succ ht, hz⟩
    | some z =>
      simp only [retry, he] at h
      exact ⟨0, Nat.zero_lt_succ k, he.trans h⟩

/-- Unchecked test bits may change which split is returned, but not its adjacency. -/
theorem drive_adj {V : Type} {G : SimpleGraph V} {P : Sym2 V → Bool}
    {hit : ℕ → Bool → V → V → Bool} {split : ℕ → V → V → Option (V × V)}
    (hs : ∀ {k a b u v}, split k a b = some (u,v) → G.Adj u v)
    {fuel : ℕ} {x y u v : V} (h : drive P hit split fuel x y = some (u,v)) :
    G.Adj u v := by
  induction fuel generalizing x y with
  | zero => simp [drive] at h
  | succ k ih =>
    cases ht : hit k false x y with
    | false => simp [drive, ht] at h
    | true =>
      cases he : split k x y with
      | none => simp [drive, ht, he] at h
      | some p =>
        obtain ⟨a,b⟩ := p
        simp [drive, ht, he] at h
        split at h
        · exact ih h
        · split at h
          · exact hs (he.trans h)
          · exact ih h

namespace Search

open Confidence MeasureTheory
open scoped PathPrinting.GraphFlow

variable {V : Type} {G : SimpleGraph V} (Q : Search G)

/-- Acceptance can reverse the sample, but it does not change the undirected edge. -/
theorem attempt_edge (est : Q.Estimates) (i : Q.Clock) (j : Q.Scale) (x y : V)
    {d : Option G.edgeSet} {u v : V} (h : Q.attempt est i j x y d = some (u,v)) :
    ∃ e : G.edgeSet, d = some e ∧ s(u,v) = e.val := by
  classical
  cases d with
  | none => simp [attempt, consider] at h
  | some e =>
    rw [attempt, consider] at h
    cases ho : orient (net G) y (fun e => Q.present est i (some e) x) e with
    | none => simp [ho] at h
    | some p =>
      simp only [ho, Option.bind_some] at h
      split at h
      · rw [Option.some.inj h] at ho
        refine ⟨e, rfl, ?_⟩
        unfold orient at ho
        split at ho
        · simp at ho
        · split at ho
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ho)
            exact net_ok G e
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ho)
            exact (Sym2.eq_swap ..).trans (net_ok G e)
      · simp at h

theorem attempt_adj (est : Q.Estimates) (i : Q.Clock) (j : Q.Scale) (x y : V)
    {d : Option G.edgeSet} {u v : V} (h : Q.attempt est i j x y d = some (u,v)) :
    G.Adj u v := by
  obtain ⟨e, _, he⟩ := Q.attempt_edge est i j x y h
  rw [← SimpleGraph.mem_edgeSet, he]
  exact e.property

variable [Fintype V] {k : ℕ}

theorem trySplit_adj (e : Q.Observations k) (ω : Q.Samples) (i : Q.Clock)
    (f : ℕ) (x y : V) {u v : V} (h : Q.trySplit e ω i f x y = some (u,v)) :
    G.Adj u v := by
  unfold trySplit at h
  split at h
  · obtain ⟨_, _, ht⟩ := retry_output _ _ _ h
    exact Q.attempt_adj _ _ _ _ _ ht
  · simp at h

theorem run_adj (e : Q.Observations k) (ω : Q.Samples) (x y : V)
    {i : Q.Clock} {u v : V} (h : Q.run e ω x y = some (i,some (u,v))) :
    G.Adj u v := by
  cases hs : Q.stop (Q.slice e none) with
  | none => simp [run, hs] at h
  | some j =>
    simp only [run, hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    apply drive_adj (G := G) ?_ h.2
    intro f a b p q hp
    exact Q.trySplit_adj e ω j f a b hp

set_option synthInstance.maxSize 512 in
theorem firstCall_adj [MeasurableSpace (Option G.edgeSet)]
    [MeasurableSingletonClass (Option G.edgeSet)] (δ : ℝ) (x y : V)
    {i : Q.Clock} {u v : V} {w : ℕ}
    (h : (some (i,some (u,v)),w) ∈ (Q.firstCall δ x y).support) : G.Adj u v := by
  classical
  unfold firstCall queryLaw at h
  obtain ⟨_, he⟩ := finiteLaw_support _ _ _ h
  exact Q.run_adj _ _ x y (congrArg Prod.fst he)

end Search

namespace CutPlan.Meter

open Hash

variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  (D : Meter Q r L)

theorem edge_adj (i : ℕ) (K : SimpleGraph V) (x : V) (P : Sym2 V → Bool) (a b : V)
    {u v : V} {w : ℕ} (hs : (some (u,v),w) ∈ (D.edge i K x P a b).support) :
    K.Adj u v := by
  let _ : MeasurableSpace (Option K.edgeSet) := ⊤
  unfold edge Paid.send at hs
  obtain ⟨⟨z,_⟩, hz, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  cases z with
  | none => simp at he
  | some z =>
    obtain ⟨j,o⟩ := z
    have ho : o = some (u,v) := congrArg Prod.fst he
    subst o
    exact (D.device i K x P).firstCall_adj D.δ a b hz

/-- Even on faulty observations or malformed stamps, a returned boundary is an edge of G. -/
theorem boundary_adj (s : Stack r L) (A : Q.Stamps) (x : V) {u v : V} {w : ℕ}
    (hs : (some (u,v),w) ∈ (D.boundary s A x).support) : G.Adj u v := by
  have hfilter (j : ℕ) : Q.filterAt D.σ A j ≤ G := G.deleteEdges_le _
  unfold boundary at hs
  split at hs
  · simp [Paid.ret] at hs
  · split at hs
    · exact hfilter 0 (D.edge_adj _ _ _ _ _ _ hs)
    · rename_i j a hsave
      obtain ⟨⟨reply,_⟩, _, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
      obtain ⟨⟨out,c⟩, ho, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
      have hout : out = some (u,v) := congrArg Prod.fst he
      subst out
      change (some (u,v),c) ∈ (match unrank D.f reply with
        | none => Paid.ret none
        | some z => D.edge j (Q.filterAt D.σ A j) x
            (outside (Q.filterAt D.σ A s.length)) x z).support at ho
      cases hu : unrank D.f reply with
      | none => simp [hu, Paid.ret] at ho
      | some z =>
        rw [hu] at ho
        exact hfilter j (D.edge_adj _ _ _ _ _ _ ho)

end CutPlan.Meter
end PathPrinting.Forest
