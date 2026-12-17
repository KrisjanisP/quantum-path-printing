module

public import PathPrinting.Entries
public import PathPrinting.Frame
public import PathPrinting.Endpoint
public import PathPrinting.Cross

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Direction
variable {V : Type} {G : SimpleGraph V} (Q : CutPlan G) {r L : ℕ}

abbrev Stack (r L : ℕ) := List (Frame r L)

/-- Local operations. The caller passes only the current pin, the
ancestor frames and the array. No terminal path or output prefix is
among the arguments. -/
structure Calls (Q : CutPlan G) (r L : ℕ) where
  exit : Stack r L → Q.Stamps → V → Option (V × V)
  tag : Stack r L → Q.Stamps → V → V × V → Option (Code r L)
  one : ℕ → Q.Stamps → Fin Q.L → Next V
  many : ℕ → Q.Stamps → Finset (Fin Q.L) → Next V

inductive Phase where
  | enter
  | back

structure Control (Q : CutPlan G) (r L : ℕ) where
  phase : Phase
  frames : Stack r L
  stamps : Q.Stamps
  pin : V

namespace Calls
variable {Q} (C : Q.Calls r L)

def boundary (s : Stack r L) (A : Q.Stamps) (x : V) : Option (V × V) :=
  if s.isEmpty then none else C.exit s A x

def code (s : Stack r L) (A : Q.Stamps) (x : V) : Option (Code r L) :=
  (C.boundary s A x).bind (C.tag s A x)

def finish (s : Stack r L) (A : Q.Stamps) (x : V) : V :=
  lastOf Q.target (C.boundary s A x)

def prepare (s : Stack r L) (A : Q.Stamps) (x : V) : Q.Stamps × ℕ :=
  Q.prepare x (C.finish s A x) s.length A (C.one s.length A) (C.many s.length A)

def cross (s : Stack r L) (A : Q.Stamps) (x : V) :=
  C.many s.length A (Q.marked A (s.length+1)) x (C.finish s A x)

/-- One control transition. The Boolean stream of a frame is handled
separately by the codec. A successful step emits zero or one vertices.
At a crossing keep the next level's stamps until the last child returns. -/
def step : Q.Control r L → Option (Q.Control r L × List V)
  | ⟨.enter,s,A,x⟩ =>
    if s.length = Q.m then some (⟨.back,s,A,x⟩,[])
    else if s.length < Q.m then
      let b := C.prepare s A x
      if 0 < b.2 ∧ b.2 ≤ 1 + Q.L*Q.N^16 then
        some (⟨.enter,⟨b.2,C.code s A x⟩ :: s,b.1,x⟩,[])
      else none
    else none
  | ⟨.back,[],_,_⟩ => none
  | ⟨.back,⟨0,_⟩ :: _,_,_⟩ => none
  | ⟨.back,⟨1,_⟩ :: s,A,x⟩ => some (⟨.back,s,Q.rewind A s.length,x⟩,[])
  | ⟨.back,⟨n+2,a⟩ :: s,A,x⟩ =>
    (C.cross s A x).map fun e => (⟨.enter,⟨n+1,a⟩ :: s,A,e.2⟩,[e.2])

end Calls

/-- The visit list is an observation of the control trace, not a
register of the machine. -/
def Control.visit {Q : CutPlan G} : Q.Control r L → List (ℕ × V)
  | ⟨.enter,s,_,x⟩ => [(s.length,x)]
  | ⟨.back,_,_,_⟩ => []

namespace Calls
variable {Q} (C : Q.Calls r L)

inductive Run : Q.Control r L → Q.Control r L → List V → List (ℕ × V) → Prop
  | done (a) : Run a a [] []
  | more {a b d out head ts} (step : C.step a = some (b,head))
      (rest : Run b d out ts) : Run a d (head ++ out) (a.visit ++ ts)

variable {C} {a b d : Q.Control r L} {out out' : List V} {ts ts' : List (ℕ × V)}

theorem Run.then_run (h : C.Run a b out ts) (g : C.Run b d out' ts') :
    C.Run a d (out ++ out') (ts ++ ts') := by
  induction h with
  | done => exact g
  | more step _ ih => simpa only [List.append_assoc] using Run.more step (ih g)

end Calls

variable (σ : Q.Seeds) {x y : V}

/-- Exact maximality, in the order of the original path. -/
structure Interval (i : ℕ) (p : G.Walk x y) : Prop where
  sub : p.IsSubwalk Q.route
  support : ∀ z, z ∈ p.support ↔ z ∈ Q.route.support ∧ (Q.graph σ x i).Reachable x z

namespace Calls
variable {Q σ} (C : Q.Calls r L)

/-- Contract for local replies along admissible stacks. The oracle can
depend on the stack but cannot look at the written output. -/
structure Exact (σ : Q.Seeds) (ok : V → Stack r L → Prop) : Prop where
  initial : ok Q.source []
  finish : ∀ (s : Stack r L) {x y : V} (p : G.Walk x y), Q.Interval σ s.length p →
    ok x s → ∀ z ∈ p.support, ∀ k, s.length ≤ k → k ≤ s.length+1 →
      C.finish s (Q.stamps σ z k) z = y
  extend : ∀ (s : Stack r L) {x y : V} (p : G.Walk x y), Q.Interval σ s.length p →
    ok x s → s.length < Q.m → ∀ z ∈ p.support, ∀ rem, 0 < rem → rem ≤ 1 + Q.L*Q.N^16 →
      ok z (⟨rem,C.code s (Q.stamps σ x s.length) x⟩ :: s)
  single : ∀ (i : ℕ), i < Q.m → ∀ {x y : V} (p : G.Walk x y), Q.Interval σ i p →
    ∀ j ∉ (Q.state σ x i).disabled,
      Scans p (Q.singleHit σ (i+1) j) (C.one i (Q.stamps σ x i) j)
  combined : ∀ (i : ℕ), i < Q.m → ∀ {x y : V} (p : G.Walk x y), Q.Interval σ i p →
    ∀ k, i ≤ k → k ≤ i+1 →
      let D := (Q.state σ x (i+1)).disabled
      Scans p (Q.combinedHit σ (i+1) D) (C.many i (Q.stamps σ x k) D)

end Calls
end PathPrinting.Forest.CutPlan
