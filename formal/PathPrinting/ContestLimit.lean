module

public import PathPrinting.ContestRead

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Runner
open SimpleGraph GraphFlow Paid

variable {V I S : Type} [DecidableEq V] [Fintype V] {D : SimpleGraph V} {x y : V}
  {read : Fetch V I} {n l m : ℕ} {ζ δ Z : ℝ} {r : Runner V I S} {R : Rules}

/-- The first live occurrence initializes the incumbent. All later
comparisons run two dry writes with independent deadlines. -/
def decideRow (r : Runner V I S) (D : SimpleGraph V) (read : Fetch V I) (x y : V)
    (n m : ℕ) (d : Fin l → Option (Contender D)) :=
  tournament (r.attempt D read x y n m) d

omit [Fintype V] in
theorem decideRow_bound (r : Runner V I S) (D : SimpleGraph V) (read : Fetch V I)
    (x y : V) (n m : ℕ) (d : Fin l → Option (Contender D)) :
    Bound (r.decideRow D read x y n m d) (l*(m+m)) :=
  tournament_bound (r.attempt_bound D read x y n m) d

theorem Required.decides (h : r.Required D read x y ζ m δ) (hr : Represents D read)
    (hn : D.dist x y ≤ n) (hδ : 0 ≤ δ)
    (hz : ζ < 1) (hZ : IsResistance D x y Z) (hg : Significant D x y ζ Z)
    {d : Fin l → Option (Contender D)} (hd : Roster D x y R ζ d) :
    Meets (r.decideRow D read x y n m d) (Chosen D x y R)
      (l*((m:ℝ)+m)) (l*(δ+δ)) :=
  tournament_meets (h.checks hr hn hδ) hz hZ hg (Nat.cast_nonneg _) hδ hd

end PathPrinting.Electrical.Runner
