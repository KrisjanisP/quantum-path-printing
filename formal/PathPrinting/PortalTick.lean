module

public import PathPrinting.PortalPublic

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open Kruskal Electrical SimpleGraph Balls Paid Inspection

/-- Every desk tick is built from the original graph's shots, even for
arbitrary saved plans, seeds, and replay stacks. -/
theorem step_builds {c : Sheet} {n : ℕ} [NeZero n] (s : c.Station n)
    (C : Dial (Fin n)) (G : SimpleGraph (Fin n)) (hb : BinaryHeight c.H)
    (t : Desk (Fin n) (c.Seed n)) : Builds (Shot G C.c) (step s C G t) := by
  cases t with
  | boot a b =>
    rw [step]
    exact (route_runs (read := calls s C G) (A := c.inspectCap C) (M := Shot G C.c)
      (fun es u v => s.runs C (G.deleteEdges_le _) hb u v) a b c.H c.w).1.send _
  | todo es arcs =>
    cases arcs with
    | nil => exact Builds.ret _ _
    | cons arc rest =>
      rcases arc with ⟨u,v,_ | z⟩ <;> exact Builds.ret _ _
  | run es rest z k st =>
    cases k with
    | zero => exact Builds.ret _ _
    | succ k =>
      rw [step]
      have he : (s.order z).graph (sub G es) ≤ G :=
        ((s.order z).sub (sub G es)).trans (G.deleteEdges_le _)
      exact (Gauge.replay_runs
        (Chart.step_runs (z := s.chart z) C.P C.c (sub G es) he c.size_binary) st).1.send _

/-- Calibration and all later ticks use only shots of subgraphs of `G`. -/
theorem program_builds {c : Sheet} {n : ℕ} [NeZero n] (s : c.Station n) (P : Settings)
    (d : Fin n → ℕ) (G : SimpleGraph (Fin n)) (x y a b : Fin n)
    (hb : BinaryHeight c.H) (t : Stage c n P) :
    Builds (Shot G d) (program s P d G x y a b t) := by
  rcases t with _ | ⟨i,t⟩
  · rw [program]
    obtain ⟨q,hq⟩ := radius_binary c
    rw [hq]
    exact (Shot.calibrate P G d x y q).send _
  · rw [program]
    exact (step_builds s (dial P d i) G hb t).send _

end PathPrinting.Blocks.Portal
