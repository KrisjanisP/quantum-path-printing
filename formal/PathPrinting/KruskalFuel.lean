module

public import PathPrinting.KruskalTariff
public import PathPrinting.KruskalIndex
public import PathPrinting.KruskalMedian

@[expose] public section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Electrical Paid

variable {V : Type} [DecidableEq V] {D G : SimpleGraph V} {H : ℕ}

theorem project_builds {Q : Pricing} {step : V → V → Paid (V × V)}
    (h : ∀ a b, Builds Q (step a b)) (n : ℕ) (a b c : V) :
    Builds Q (project step n a b c) := by
  induction n generalizing a b c with
  | zero => exact Builds.ret _ _
  | succ n ih =>
    rw [project]
    split
    · exact Builds.ret _ _
    split
    · exact Builds.ret _ _
    split
    · exact Builds.ret _ _
    apply (h _ _).seq
    intro e
    apply (h _ _).seq
    intro f
    apply (h _ _).seq
    intro g
    split_ifs <;> exact ih _ _ _

variable [Fintype V]

/-- Even after an incorrect answer the schedule stays within the
same power budget, with measurements in subgraphs of G. -/
theorem voltageStep_runs (C : Dial V) (hd : D ≤ G) (hh : BinaryHeight H)
    (key : Sym2 V → ℕ) (d : ℕ) (decode : ℕ → V × V) (n : ℕ) (x y : V) :
    let p := voltageStep C.P C.c H C.i G D key d decode n x y
    Builds (Shot G C.c) p ∧ Bound p (n*(d+5)*C.stride) := by
  dsimp only [voltageStep]
  refine ⟨findStep_builds (pivot_builds (query_builds C hd hh key) d decode)
    (classify_builds C (le_refl G) hh x y) n x y,?_⟩
  rw [show n*(d+5)*C.stride = n*((d+1)*C.stride + 2*(2*C.stride)) by ring]
  exact findStep_bound (pivot_bound (query_bound C H D key) d decode)
    (classify_bound C H G x y) n x y

theorem project_runs (C : Dial V) (hd : D ≤ G) (hh : BinaryHeight H)
    (key : Sym2 V → ℕ) (d : ℕ) (decode : ℕ → V × V) (n : ℕ) (x y z : V) :
    let p := project (pivot d decode (query C.P C.c H C.i D key)) n x y z
    Builds (Shot G C.c) p ∧ Bound p (3*n*((d+1)*C.stride)) :=
  ⟨project_builds (pivot_builds (query_builds C hd hh key) d decode) n x y z,
    project_bound (pivot_bound (query_bound C H D key) d decode) n x y z⟩

end PathPrinting.Blocks.Kruskal
