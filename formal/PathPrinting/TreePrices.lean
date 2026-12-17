module

public import PathPrinting.TreeRoute

@[expose] public section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Electrical Paid

variable {V : Type} [Fintype V] [DecidableEq V] {D G : SimpleGraph V} {H : ℕ}

theorem advance_runs (C : Dial V) (hd : D ≤ G) (hh : BinaryHeight H)
    (key : Sym2 V → ℕ) (d : ℕ) (decode : ℕ → V × V) (n : ℕ) (x y z : V) :
    let p := advance C.P C.c H C.i D key d decode n x y z
    Builds (Shot G C.c) p ∧ Bound p (fee d n*C.stride) := by
  have hp : puncture D z ≤ G := (D.deleteEdges_le _).trans hd
  have hpoint (u : V) := project_runs C hd hh key d decode (3*n) x z u
  dsimp only [advance,movePin]
  constructor
  · exact (findStep_builds (pivot_builds (query_builds C hp hh key) d decode)
      (fun u => (hpoint u).1.send _) n x y).seq fun e => (hpoint e.1).1
  · rw [show fee d n*C.stride =
      n*((d+1)*C.stride + 2*(3*(3*n)*((d+1)*C.stride))) +
        3*(3*n)*((d+1)*C.stride) by unfold fee; ring]
    exact (findStep_bound (pivot_bound (query_bound C H (puncture D z) key) d decode)
      (fun u => (hpoint u).2.send _) n x y).seq fun e => (hpoint e.1).2

end PathPrinting.Blocks.Kruskal
