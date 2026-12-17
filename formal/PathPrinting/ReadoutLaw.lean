module

public import PathPrinting.WalkReadout

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open Schedule Slots Terminal
open scoped GraphFlow
variable {V X : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a w : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X}

namespace Search
variable (A : Search G)

def testReadout : A.Test → WalkReadout V Bool
  | .inl _ => .single G A.root A.c A.H ∅
  | .inr (_,.inl (e,x,y)) => .single (A.remove e) x A.c A.H {y}
  | .inr (_,.inr (j,extra,x,y)) => .pair G x y A.c (A.size j extra) (-1) 17

def labelReadout {r : ℕ} (q : LabelTask V r) : MemberIndex A.K r → WalkReadout V Bool
  | .inl _ => .single G A.root A.c A.H ∅
  | .inr (_,j) => .single q.F q.pin A.c A.H (below q.label q.target j)

def rowReadout (i : A.Row) : WalkReadout V (Option G.edgeSet) :=
  .edge G i.2.2.1 i.2.2.2 A.c (2^i.2.1.val)

theorem testReadout_law (i : A.Test) :
    (A.testReadout i).Realizes (A.testClock i)
      (binaryPMF (A.mean i) (A.mean_range i)) (A.testSteps i) := by
  rcases i with t | ⟨i,⟨e,x,y⟩ | ⟨j,f,x,y⟩⟩
  · have h := WalkReadout.single_law (ComponentTest.atClock t) G A.root A.c A.H
      (if t.2 then ∅ else ∅) (A.mean_range (.inl t))
    rw (occs := .pos [1]) [ite_self] at h
    exact h
  · exact WalkReadout.single_law (4*tick i) (A.remove e) x A.c A.H {y}
      (A.mean_range (.inr (i,.inl (e,x,y))))
  · exact WalkReadout.pair_law (longClock i) G x y A.c (A.size j f) (-1) 17
      (Or.inr rfl) (A.mean_range (.inr (i,.inr (j,f,x,y))))

theorem labelReadout_law {r : ℕ} (q : LabelTask V r) (i : MemberIndex A.K r) :
    (A.labelReadout q i).Realizes (A.memberClock i)
      (binaryPMF (A.labelMean (fun _ : Unit => q) ((),i)) (A.label_range _ _))
      (A.slotPrice 1 i) := by
  rw [A.memberClock_steps,one_mul]
  rcases i with t | ⟨i,j⟩
  · have h := WalkReadout.single_law (ComponentTest.atClock t) G A.root A.c A.H
      (if t.2 then ∅ else ∅) (A.label_range (fun _ : Unit => q) ((),.inl t))
    rw (occs := .pos [1]) [ite_self] at h
    exact h
  · exact WalkReadout.single_law (4*tick i) q.F q.pin A.c A.H (below q.label q.target j)
      (A.label_range (fun _ : Unit => q) ((),.inr (i,j)))

theorem rowReadout_law (i : A.Row) :
    (A.rowReadout i).Realizes (longClock i.1) (A.pmf i) (steps (longClock i.1) 17) := by
  rcases i with ⟨i,j,x,y⟩
  have h : (2:ℝ)^j.val = ((2^j.val : ℕ) : ℝ) := by simp
  simp only [pmf,h]
  exact WalkReadout.edge_law (longClock i) G x y A.c (2^j.val)
    (minus_norm (A.two x y (2^j.val)) (↑(2^j.val : ℕ)) i)

end Search

namespace ClockReading

/-- Recover the parameters by cases on the actual address, without
inspecting the law or taking a square root of the reply probabilities. -/
def readout : ClockReading p a c T X μ w → WalkReadout V X
  | .scale i j => .pair G s t c (dyadic i) (probeSign j.2) 10
  | .root u σ j _ => .pair (G.deleteEdges ((scheme p u a).cuts σ 0 ∅)) s t c u (probeSign j.2) 10
  | .test (A := A) _ i => A.testReadout i
  | .label (A := A) _ q i _ => A.labelReadout q i
  | .edge (A := A) _ i => A.rowReadout i

theorem readout_law (z : ClockReading p a c T X μ w) : z.readout.Realizes z.clock μ w := by
  cases z with
  | scale i j =>
    exact WalkReadout.pair_law (tick j.1) G s t c (dyadic i) (probeSign j.2) 10
      (probeSign_eq _) ((terminalLayout G s t c (dyadic i)).probeP_mem _ 10 _ j)
  | root u σ j _ =>
    let F := G.deleteEdges ((scheme p u a).cuts σ 0 ∅)
    exact WalkReadout.pair_law (tick j.1) F s t c u (probeSign j.2) 10
      (probeSign_eq _) ((terminalLayout F s t c u).probeP_mem _ 10 _ j)
  | @test _ F A l i => exact A.testReadout_law i
  | @label _ F A l q i _ => exact A.labelReadout_law q i
  | @edge _ F A l i => exact A.rowReadout_law i

end ClockReading
end PathPrinting.Forest
