module

public import PathPrinting.InspectFirst
public import PathPrinting.InspectChain

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open Kruskal SimpleGraph Paid

/-- At index j, the pivot is computed on the retained tree. The
deletion comparison takes the two current remainder pins and one
edge, with no restriction on the keys of other edges. -/
structure Gauge (V : Type) where
  key : Sym2 V → ℕ
  cut : ℕ → ℕ
  budget : ℕ
  step : ℕ → V → V → Paid (V × V)
  test : ℕ → V → V → Sym2 V → Paid Bool

abbrev Reply (V : Type) := Sym2 V ⊕ ℕ

variable {V : Type} {T D : SimpleGraph V} {a b u v : V}

def total (t : ℕ) : Reply V → Reply V
  | .inl e => .inl e
  | .inr n => .inr (t+n)

namespace Gauge
variable [DecidableEq V]

def locate (g : Gauge V) (j : ℕ) (a b : V) :=
  find g.key (g.cut j) (g.step j) g.budget a b

/-- A positive comparison stops both loops. A completed lower
level returns only its count. The right recursion is a tail call. -/
def row (g : Gauge V) (down : V → V → Paid (Reply V)) (j : ℕ) :
    ℕ → V → V → ℕ → Paid (Reply V)
  | 0, a, b, t => (down a b).send (total t)
  | f+1, a, b, t =>
    (g.locate j a b).seq fun
      | none => (down a b).send (total t)
      | some (u,v) =>
        (g.test j a b s(u,v)).seq fun yes =>
          if yes then ret (.inl s(u,v)) else
            (down a u).seq fun
              | .inl e => ret (.inl e)
              | .inr i => g.row down j f v b (t+i+1)

def scan (g : Gauge V) : ℕ → V → V → Paid (Reply V)
  | 0, _, _ => ret (.inr 0)
  | j+1, a, b => g.row (g.scan j) j g.budget a b 0

end Gauge

variable [Fintype V]

/-- A positive reply records the edge, a negative sweep supplies a
certificate on the unthinned graph. No certificate is a program input. -/
def Report (ht : T ≤ D) (P : Sym2 V → Prop) (p : T.Walk a b) (t : ℕ) : Reply V → Prop
  | .inl e => P e
  | .inr n => ∃ i, Counted D (p.mapLe ht) i ∧ n = t+i

variable {ht : T ≤ D} {P : Sym2 V → Prop} {p : T.Walk a b} {z : Reply V} {i t : ℕ}

theorem Report.add (h : Report ht P p 0 z) (t : ℕ) : Report ht P p t (total t z) := by
  cases z with
  | inl => exact h
  | inr n =>
    obtain ⟨i,hi,he⟩ := h
    exact ⟨i,hi,by omega⟩

theorem Report.join {l : T.Walk a u} {r : T.Walk v b} {he : T.Adj u v} {L : ℝ}
    (hp : p = l.append (r.cons he)) (hl : (p.length:ℝ) ≤ L)
    (h : Test (D.deleteEdges {s(u,v)}) a b (4*L) false) (hi : Counted D (l.mapLe ht) i)
    (hr : Report ht P r (t+i+1) z) : Report ht P p t z := by
  cases z with
  | inl => exact hr
  | inr n =>
    obtain ⟨j,hj,hz⟩ := hr
    refine ⟨i+1+j,?_,by omega⟩
    rw [hp,Walk.mapLe_append]
    exact .step (l.mapLe ht) (ht he) (r.mapLe ht) (by simpa only [hp,Walk.length_append,Walk.length_cons,
      Walk.length_mapLe] using hl) h hi hj

end PathPrinting.Blocks.Inspection
