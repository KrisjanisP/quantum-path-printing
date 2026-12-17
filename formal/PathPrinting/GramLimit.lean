module

public import PathPrinting.GramClip
public import PathPrinting.GramPoint
public import PathPrinting.GramCircuit

@[expose] public section
namespace PathPrinting.Deferred.Panel
open Adversary
variable {I X A V Y : Type} [Fintype I] [Fintype X] [Fintype Y] [Nonempty X] {T : ℕ}

/-- No common workspace or local time bound is required. A single
T-query circuit succeeds on all tested pairs with liminf mass at least
2/3. Compactness is applied to realizable state trajectories, not just
to the success probabilities. -/
theorem limit (o : X → I → A) (out : Y → List V) (encode : List V → Y)
    (he : ∀ y, encode (out y) = y) {d : ℕ → (I → A) → PMF (List V)}
    (hd : ∀ j, Measured T (d j)) :
    ∃ c : Circuit I A (Room I X Y T) (Bank I (Room I X Y T)) (List V),
      ∀ x y, Approaches d (o x) (out y) → c.Wins T (o x) (out y) := by
  classical
  choose f hv hs using fun j => fit o out encode he (hd j)
  obtain ⟨v,k,h,hk,hl⟩ := select f hv
  refine ⟨h.circuit out,fun x y ha => (h.correct out x _).mpr ?_⟩
  exact ha.bound hk (score_limit out (f := f ∘ k) hl x (out y)) (fun j => hs (k j) x y)

end PathPrinting.Deferred.Panel
