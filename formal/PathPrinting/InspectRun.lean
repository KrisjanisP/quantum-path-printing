module

public import PathPrinting.InspectPair

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection.Sheet
open Kruskal Electrical SimpleGraph Balls Paid
variable {c : Sheet} {n : ℕ} {G D : SimpleGraph (Fin n)}

def pivotCap (c : Sheet) (P : Settings) := (c.d+1)*ceiling P
def scanCap (c : Sheet) (P : Settings) := Gauge.hard c.B (c.pivotCap P) c.l
def ticks (c : Sheet) (n : ℕ) := (c.l*(2*c.B+1)+1)*n+1
def printCap (c : Sheet) (n : ℕ) (P : Settings) := c.ticks n*(c.B*c.pivotCap P)
def inspectCap (c : Sheet) (C : Dial (Fin n)) :=
  C.stride+(c.h*(c.tape n+C.stride)+c.scanCap C.P)

namespace Station
variable (s : c.Station n) (C : Dial (Fin n))

theorem attempt_runs (hd : D ≤ G) (a b : Fin n) :
    Builds (Shot G C.c) (s.attempt C D a b) ∧
      Bound (s.attempt C D a b) (c.tape n+C.stride) := by
  obtain ⟨hb,hk⟩ := Thin.draw_runs G C.c c.l (width n c.h)
  unfold attempt ask
  exact ⟨hb.seq fun z =>
    ((C.shared_code (((s.order z).sub D).trans hd) c.L_binary a b).send _).send _,
    hk.seq fun z => ((C.shared_bound ((s.order z).graph D) c.L a b).send _).send _⟩

variable [NeZero n]

theorem print_runs (hd : D ≤ G) (a b : Fin n) (z : c.Seed n) :
    Builds (Shot G C.c) (s.print C D a b z) ∧
      Bound (s.print C D a b z) (c.printCap n C.P) := by
  obtain ⟨hb,hk⟩ := Chart.print_runs (z := s.chart z) C.P C.c D (((s.order z).sub D).trans hd)
    c.size_binary c.l a b
  unfold Gauge.limit at hk
  rw [Fintype.card_fin] at hk
  exact ⟨hb,hk⟩

theorem scan_runs (hd : D ≤ G) (a b : Fin n) (z : c.Seed n) :
    Builds (Shot G C.c) (s.scan C D a b z) ∧ Bound (s.scan C D a b z) (c.scanCap C.P) :=
  Chart.scan_runs (z := s.chart z) C.P C.c hd ((s.order z).sub D) c.size_binary c.l a b

private theorem chain {X Y : Type} {p : Paid X} {Q : Pricing} {f : X → Paid Y} {u v : ℕ}
    (h : Builds Q p ∧ Bound p u) (hf : ∀ x, Builds Q (f x) ∧ Bound (f x) v) :
    Builds Q (p.seq f) ∧ Bound (p.seq f) (u+v) :=
  ⟨h.1.seq fun x => (hf x).1,h.2.seq fun x => (hf x).2⟩

theorem runs (hd : D ≤ G) (hh : BinaryHeight c.H) (a b : Fin n) :
    Builds (Shot G C.c) (s.inspect C D a b) ∧ Bound (s.inspect C D a b) (c.inspectCap C) := by
  have hr : Builds (Shot G C.c) (ask C.P C.c c.H C.i D a b) ∧
      Bound (ask C.P C.c c.H C.i D a b) C.stride :=
    ⟨(C.shared_code hd hh a b).send _,(C.shared_bound _ _ _ _).send _⟩
  rw [inspect,inspectCap]
  refine chain hr ?_
  rintro (_|_)
  · exact ⟨Builds.ret _ _,ret_bound _ _⟩
  rw [ite_eq_left rfl]
  obtain ⟨hb,hk⟩ := s.attempt_runs C hd a b
  refine chain ⟨retryNone_builds hb c.h,retryNone_bound hk c.h⟩ ?_
  rintro (_|z)
  · exact ⟨Builds.ret _ _,ret_bound _ _⟩
  obtain ⟨hb',hk'⟩ := s.scan_runs C hd a b z
  exact ⟨hb'.send _,hk'.send _⟩

end Station
end PathPrinting.Blocks.Inspection.Sheet
