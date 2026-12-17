module

public import PathPrinting.TreeTrial
public import PathPrinting.TreeBudget

@[expose] public section
namespace PathPrinting.Blocks.Kruskal.Roll
open SimpleGraph Electrical Paid

variable {V X Y : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u v : ℕ}

/-- Every attempt pays for both seeds. No assumptions on their
statistical quality, the decoded endpoints or the measurement outcomes. -/
theorem runs (r : Roll V X Y) (C : Dial V) (x y : V)
    (hj : BinaryHeight r.J) (hl : BinaryHeight r.L) (hk : BinaryHeight r.K)
    (hh : BinaryHeight r.H)
    (hu : Builds (Shot G C.c) r.first) (hv : Builds (Shot G C.c) r.more)
    (ha : Bound r.first u) (hb : Bound r.more v) (k : ℕ) :
    Builds (Shot G C.c) (retryNone (r.run C G x y) k) ∧
      Bound (retryNone (r.run C G x y) k) (k*(u+v+r.probes*C.stride)) := by
  have hp (a : X) := front_runs C ((r.old a).sub G) hj hl (r.old a).key r.d r.decode r.n x y
  have hf (a : X) (b : Y) := finish_runs C ((r.fresh a b).sub G) hl hk hh
    (r.fresh a b).key r.d r.decode r.n r.w x y
  constructor
  · apply retryNone_builds
    apply Builds.seq
    · exact hu.seq fun a => (hp a).1.seq fun _ => hv.send _
    · rintro ⟨a,b,_|e⟩
      · exact Builds.ret _ _
      · exact (hf a b e).1
  · apply retryNone_bound
    rw [show u+v+r.probes*C.stride = u+(frontFee r.d r.n*C.stride+v)+
      2*sideFee r.d r.n r.w*C.stride by unfold probes; ring]
    apply Bound.seq
    · exact ha.seq fun a => (hp a).2.seq fun _ => hb.send _
    · rintro ⟨a,b,_|e⟩
      · exact ret_bound _ _
      · exact (hf a b e).2

end PathPrinting.Blocks.Kruskal.Roll
