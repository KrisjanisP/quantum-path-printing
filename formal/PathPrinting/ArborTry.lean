module

public import PathPrinting.ArborWide

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open SimpleGraph Dialogue
open scoped Classical

variable {V : Type} [Fintype V] {F : SimpleGraph V} (Q : Search F)
    (P : Sym2 V → Bool) (n k : ℕ) (p : Phase V k) (i : Q.Clock) (j : Q.Scale) (x y : V)

private theorem wider_orient (z : F.edgeSet) :
    Q.Agrees P n k (Genuine F) (Q.orientScan n k p i x y z)
      ((Q.wide P).orientScan n k p i x y (wire z)) := by
  have hs : Q.Agrees P n k (fun _ => True) (Q.sense n k p i (some z) x y)
      ((Q.wide P).sense n k p i (some (wire z)) x y) := by
    unfold sense Dialogue.get
    apply Inclusion.Matches.ask
    intro r
    exact .stop trivial
  have hadj : F.Adj ((net F).tail z) ((net F).head z) := by
    apply (mem_edgeSet (G := F)).mp
    rw [net_ok F z]
    exact z.property
  unfold orientScan
  apply hs.chain
  intro b
  cases b with
  | true => exact .stop trivial
  | false =>
    have ht : (net (⊤ : SimpleGraph V)).tail (wire z) = (net F).tail z := rfl
    by_cases hy : y = (net F).tail z
    · subst y
      simp only [Bool.false_eq_true, ↓reduceIte, ht]
      refine .stop ?_
      exact hadj.symm
    · have hy' : y ≠ (net (⊤ : SimpleGraph V)).tail (wire z) := hy
      simp only [Bool.false_eq_true, ↓reduceIte, hy, hy', Dialogue.get]
      apply Inclusion.Matches.ask
      intro r
      change ℝ at r
      by_cases hr : 1/8 < r
      · erw [ite_eq_left hr]
        refine .stop ?_
        exact hadj
      · erw [ite_eq_right hr]
        refine .stop ?_
        exact hadj.symm

private theorem wider_length :
    Q.Agrees P n k (fun _ => True) (Q.lengthRead n k p i j x y)
      ((Q.wide P).lengthRead n k p i j x y) := by
  by_cases h : x = y
  · simp only [lengthRead, h, ↓reduceIte]
    exact .stop trivial
  · simp only [lengthRead, h, ↓reduceIte, Dialogue.get]
    apply Inclusion.Matches.ask
    intro r
    exact .stop trivial

private theorem wider_judge (u v : V) (h : F.Adj u v) :
    Q.Agrees P n k (Genuine F) (Q.judgeScan n k p i j x y u v)
      ((Q.wide P).judgeScan n k p i j x y u v) := by
  have hl (t : ℝ) : Q.Agrees P n k (fun _ => True)
      (if u = y then .stop t else Q.lengthRead n k p i j x u)
      (if u = y then .stop t else (Q.wide P).lengthRead n k p i j x u) := by
    by_cases hu : u = y
    · simp only [hu, ↓reduceIte]
      exact .stop trivial
    · simp only [hu, ↓reduceIte]
      exact Q.wider_length P n k p i j x u
  have hr (t : ℝ) : Q.Agrees P n k (fun _ => True)
      (if v = x then .stop t else Q.lengthRead n k p i j v y)
      (if v = x then .stop t else (Q.wide P).lengthRead n k p i j v y) := by
    by_cases hv : v = x
    · simp only [hv, ↓reduceIte]
      exact .stop trivial
    · simp only [hv, ↓reduceIte]
      exact Q.wider_length P n k p i j v y
  unfold judgeScan
  apply (Q.wider_length P n k p i j x y).chain
  intro t
  apply (hl t).chain
  intro l
  apply (hr t).chain
  intro r
  by_cases hc : 5*l ≤ 4*t ∧ 5*r ≤ 4*t
  · simp only [hc]
    exact .stop h
  · simp only [hc, ↓reduceIte]
    exact .stop trivial

theorem wider_attempt (d : Option F.edgeSet) :
    Q.Agrees P n k (Genuine F) (Q.attemptScan n k p i j x y d)
      ((Q.wide P).attemptScan n k p i j x y (d.map wire)) := by
  cases d with
  | none => exact .stop trivial
  | some z =>
    simp only [Option.map_some, attemptScan]
    apply (Q.wider_orient P n k p i x y z).bind
    rintro (_ | ⟨u,v⟩) h
    · exact .stop trivial
    · exact Q.wider_judge P n k p i j x y u v h

end PathPrinting.Forest.Search
