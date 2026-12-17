module

public import PathPrinting.ArborWide

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search
open SimpleGraph Dialogue

variable {V : Type} [Fintype V] {F : SimpleGraph V} (Q : Search F)
    (P : Sym2 V → Bool) (n k : ℕ) (i : Q.Clock) (f : Fin (rounds V))

theorem wider_climb (x y : V) :
    Q.Agrees P n k (fun _ => True) (Q.climb n k i f x y)
      ((Q.wide P).climb n k i f x y) := by
  have scan (l s : ℕ) :
      Q.Agrees P n k (fun _ => True) (Q.ladderScan n k i f x y s l)
        ((Q.wide P).ladderScan n k i f x y s l) := by
    induction l generalizing s with
    | zero => exact .stop trivial
    | succ l ih =>
      by_cases hs : s ≤ Q.b+1
      · have hs' : s ≤ (Q.wide P).b+1 := hs
        simp only [ladderScan, hs, hs', ↓reduceDIte]
        by_cases hxy : x = y
        · simp only [hxy, ↓reduceIte]
          exact .stop trivial
        · simp only [hxy, ↓reduceIte]
          apply Inclusion.Matches.ask
          intro v
          change ℝ at v
          by_cases hv : 1/2 ≤ v
          · erw [ite_eq_left hv,ite_eq_left hv]
            exact .stop trivial
          · erw [ite_eq_right hv,ite_eq_right hv]
            exact ih (s+1)
      · have hs' : ¬ s ≤ (Q.wide P).b+1 := hs
        simp only [ladderScan, hs, hs', ↓reduceDIte]
        exact .stop trivial
  exact scan (Q.b+2) 0

theorem wider_hit (b : Bool) (x y : V) :
    Q.Agrees P n k (fun _ => True) (Q.queryHit n k i f b x y)
      ((Q.wide P).queryHit n k i f b x y) := by
  by_cases hxy : x = y
  · simp only [queryHit, hxy, ↓reduceIte]
    exact .stop trivial
  · simp only [queryHit, hxy, ↓reduceIte, Dialogue.get]
    apply Inclusion.Matches.ask
    intro v
    exact .stop trivial

end PathPrinting.Forest.Search
