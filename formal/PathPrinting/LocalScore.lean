module

public import PathPrinting.LocalWeight
public import PathPrinting.LocalModel

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Machine
variable {I A H B C V : Type} [Fintype I] [Fintype B] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (m : Machine I A H B C V)
    (j : ℕ) (o : I → A) (w : List V)

/-- At a boundary we either halted, can make one more query, or ran
out of local steps. A timeout and a pending query at cap both lose. -/
def boundary : ℕ → Reward I H C V
  | 0 => Press.leaf w
  | t+1 => fun z v =>
    match z.1 with
    | none => Press.leaf w z v
    | some c =>
      match m.instruction c with
      | some _ => 0
      | none => m.gap j (boundary t) (m.after c,z.2) (m.fetch o c v)

/-- Sum of squared norms of exactly the halting leaves with output w,
at most T queries, and at most j local steps in each of the T+1 gaps.
The cap includes pre-query preparation and post-query processing. -/
def success (T : ℕ) : ℝ :=
  m.gap j (m.boundary j o w T) (m.init,[]) m.start

def probability (T : ℕ) (o : I → A) (w : List V) : ℝ :=
  sSup (Set.range fun j => m.success j o w T)

def Wins (T : ℕ) (o : I → A) (w : List V) : Prop :=
  2/3 ≤ m.probability T o w

theorem expired (T : ℕ) (z : Option C × List V) (v : Bank I H)
    {g} (h : z.1.bind m.instruction = some g) : m.boundary j o w T z v = 0 := by
  rcases z with ⟨_|c,u⟩
  · contradiction
  · change m.instruction c = _ at h
    cases T <;> simp [boundary,Press.leaf,h]

end PathPrinting.Deferred.Machine
