module

public import PathPrinting.PortalOrder
public import PathPrinting.PortalBound

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open Kruskal Electrical SimpleGraph Balls Paid Inspection

variable {c : Sheet} {n : ℕ} [NeZero n] (s : c.Station n) (C : Dial (Fin n))
    (G : SimpleGraph (Fin n))

theorem showArcs_runs (es : List (Sym2 (Fin n))) (arcs : List (Arc (Fin n) (c.Seed n))) :
    Builds (Shot G C.c) (showArcs s C G es arcs) ∧
      Bound (showArcs s C G es arcs) (arcs.length*c.printCap n C.P) := by
  induction arcs with
  | nil => exact ⟨Builds.ret _ _,ret_bound _ _⟩
  | cons a rest ih =>
    rw [List.length_cons,Nat.succ_mul,add_comm]
    rcases a with ⟨u,v,_|z⟩
    · rw [showArcs]
      exact ⟨ih.1.send _,(ih.2.send _).weaken (Nat.le_add_left _ _)⟩
    rw [showArcs]
    have hd : sub G es ≤ G := G.deleteEdges_le _
    have hp := s.print_runs C hd u v z
    have hh (r : Bool × List (Fin n)) :
        Builds (Shot G C.c) (Scribe.chain (showArcs s C G es rest) r) ∧
          Bound (Scribe.chain (showArcs s C G es rest) r) (rest.length*c.printCap n C.P) := by
      unfold Scribe.chain
      split
      · exact ⟨ih.1.send _,ih.2.send _⟩
      · exact ⟨Builds.ret _ _,ret_bound _ _⟩
    exact ⟨hp.1.seq fun r => (hh r).1,hp.2.seq fun r => (hh r).2⟩

def hard (c : Sheet) (C : Dial (Fin n)) :=
  tests c.w*c.inspectCap C + width c.w*c.printCap n C.P

theorem runs (hb : BinaryHeight c.H) (a b : Fin n) :
    Builds (Shot G C.c) (print s C G a b) ∧ Bound (print s C G a b) (hard c C) := by
  have hr := route_runs (read := calls s C G) (A := c.inspectCap C) (M := Shot G C.c)
    (fun es u v => s.runs C (G.deleteEdges_le _) hb u v) a b c.H c.w
  have hf (p : Option (Plan (Fin n) (c.Seed n))) :
      Builds (Shot G C.c) (showPlan s C G p) ∧
        Bound (showPlan s C G p) (width c.w*c.printCap n C.P) := by
    cases p with
    | none => exact ⟨Builds.ret _ _,ret_bound _ _⟩
    | some p =>
      rw [showPlan]
      split
      · rename_i h
        obtain ⟨hu,hv⟩ := showArcs_runs s C G p.1 p.2
        exact ⟨hu,hv.weaken (Nat.mul_le_mul_right _ h.2)⟩
      · exact ⟨Builds.ret _ _,ret_bound _ _⟩
  rw [print_eq,film,hard]
  exact ⟨hr.1.seq fun p => (hf p).1,hr.2.seq fun p => (hf p).2⟩

end PathPrinting.Blocks.Portal
