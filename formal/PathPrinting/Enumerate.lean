module

public import PathPrinting.Bisect

@[expose] public section

namespace PathPrinting.Forest

open SimpleGraph

def countFirst {V : Type} (next : V → V → Option (V × V)) (y : V) :
    ℕ → V → ℕ
  | 0, _ => 0
  | n+1, x =>
    match next x y with
    | none => 0
    | some (_,v) => 1 + countFirst next y n v

theorem countFirst_spec {V : Type} {G : SimpleGraph V} {x y : V}
    (P : Sym2 V → Bool) (next : V → V → Option (V × V))
    (p : G.Walk x y)
    (hn : ∀ ⦃a b⦄ (w : G.Walk a b), w.IsSubwalk p → next a b = scan P w)
    (B : ℕ) :
    countFirst next y B x = min B (p.edges.filter P).length := by
  induction p generalizing B with
  | nil =>
    have h := hn .nil (Walk.isSubwalk_rfl _)
    simp only [scan] at h
    cases B <;> simp [countFirst, h]
  | @cons a b c h w ih =>
    have htail : w.IsSubwalk (Walk.cons h w) := w.isSubwalk_cons h
    have hn' : ∀ ⦃a b⦄ (q : G.Walk a b), q.IsSubwalk w → next a b = scan P q :=
      fun {_ _} q hq => hn q (hq.trans htail)
    have hfirst := hn (Walk.cons h w) (Walk.isSubwalk_rfl _)
    have hnext := hn w htail
    cases he : P s(a,b) with
    | false =>
      have heq : next a c = next b c := by
        have hfirst' : next a c = scan P w := by simpa [scan, he] using hfirst
        exact hfirst'.trans hnext.symm
      have hcount : countFirst next c B a = countFirst next c B b := by
        cases B with
        | zero => rfl
        | succ B => simp only [countFirst, heq]
      rw [hcount, ih hn' B]
      simp [Walk.edges_cons, he]
    | true =>
      cases B with
      | zero => simp [countFirst]
      | succ B =>
        have hsome : next a c = some (a,b) := by simpa [scan, he] using hfirst
        simp only [countFirst, hsome, Walk.edges_cons, List.filter_cons, he,
          ↓reduceIte, List.length_cons]
        rw [ih hn' B]
        omega

theorem countFirst_local {V : Type} (next next' : V → V → Option (V × V))
    (y : V) (h : ∀ a, next a y = next' a y) (B : ℕ) (x : V) :
    countFirst next y B x = countFirst next' y B x := by
  induction B generalizing x with
  | zero => rfl
  | succ B ih =>
    simp only [countFirst, h]
    split
    · rfl
    · simp only [ih]

end PathPrinting.Forest
