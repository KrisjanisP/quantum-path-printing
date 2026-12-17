module

public import PathPrinting.InspectRow
public import PathPrinting.InspectToll

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open Kruskal SimpleGraph Paid

variable {V : Type} {T D : SimpleGraph V} {a b u v : V}
    {key : Sym2 V → ℕ} {k : ℕ} {p : T.Walk a b}

theorem first_parts {l : T.Walk a u} {r : T.Walk v b} {he : T.Adj u v}
    (hp : p = l.append (r.cons he)) : l.IsSubwalk p ∧ r.IsSubwalk p := by
  exact ⟨⟨.nil,r.cons he,by simpa using hp⟩,
    ⟨l.concat he,.nil,by simpa [Walk.concat_append] using hp⟩⟩

namespace Gauge
variable {g : Gauge V} {w : ℕ → V → ℝ} {j : ℕ}

/-- Local allowance w j a covers one pivot or one deletion test
anywhere in the piece starting at a. Reserve for all left descents
and for the final search on the remainder. -/
def rate (g : Gauge V) (w : ℕ → V → ℝ) (i : ℕ) (x : V) :=
  (g.budget:ℝ)*(g.budget*w i x+w i x)

def due (g : Gauge V) (w : ℕ → V → ℝ) (j : ℕ) (p : T.Walk a b) :=
  toll g.key g.cut (g.rate w) j p

def left (g : Gauge V) (w : ℕ → V → ℝ) (j : ℕ) (x : V) (f : ℕ) (p : T.Walk a b) :=
  (f:ℝ)*(g.budget*w j x+w j x)+g.due w j p

theorem due_nonneg (hw : ∀ i v, 0 ≤ w i v) (g : Gauge V) (j : ℕ) (p : T.Walk a b) :
    0 ≤ g.due w j p := by
  apply toll_nonneg
  intro i v
  have := hw i v
  unfold rate
  positivity

theorem due_split (hc : Monotone g.cut) (hk : g.cut j ≤ g.key s(u,v))
    (l : T.Walk a u) (he : T.Adj u v) (r : T.Walk v b) :
    g.due w j (l.append (r.cons he)) = g.due w j l + g.due w j r :=
  toll_split hc hk l he r

theorem due_step (h : ∀ e ∈ p.edges, g.key e < g.cut (j+1)) :
    g.due w (j+1) p = g.left w j a g.budget p := toll_step h

theorem left_nonneg (hw : ∀ i v, 0 ≤ w i v) (g : Gauge V) (j : ℕ) (x : V)
    (f : ℕ) (p : T.Walk a b) : 0 ≤ g.left w j x f p := by
  have := hw j x
  exact add_nonneg (by positivity) (due_nonneg hw _ _ _)

theorem left_succ (g : Gauge V) (w : ℕ → V → ℝ) (j : ℕ) (x : V) (f : ℕ) (p : T.Walk a b) :
    g.left w j x (f+1) p = g.budget*w j x+(w j x+g.left w j x f p) := by
  unfold left
  rw [Nat.cast_succ]
  ring

theorem left_split {l : T.Walk a u} {r : T.Walk v b} {he : T.Adj u v}
    (hc : Monotone g.cut) (hp : p = l.append (r.cons he)) (hk : g.cut j ≤ g.key s(u,v))
    (w : ℕ → V → ℝ) (x : V) (f : ℕ) :
    g.left w j x f p = g.due w j l + g.left w j x f r := by
  rw [hp,left,left,due_split hc hk]
  ring

end Gauge

/-- Correctness target for a positive test: the cut is on this
route, and the same two endpoints remain connected when it is removed. -/
def Loose (D : SimpleGraph V) (p : T.Walk a b) (e : Sym2 V) : Prop :=
  e ∈ p.edges ∧ ∃ x y, e = s(x,y) ∧ (D.deleteEdges {e}).Reachable x y

theorem Loose.sub {q : T.Walk u v} {e : Sym2 V} (h : Loose D q e) (hq : q.IsSubwalk p) :
    Loose D p e := ⟨hq.edges_subset h.1,h.2⟩

theorem loose_of_test [Fintype V] {l : T.Walk a u} {r : T.Walk v b} {he : T.Adj u v}
    {L : ℝ} (ht : T ≤ D) (hs : p.IsPath) (hp : p = l.append (r.cons he))
    (hl : (p.length:ℝ) ≤ L) (h : Test (D.deleteEdges {s(u,v)}) a b (4*L) true) :
    Loose D p s(u,v) := by
  refine ⟨by simp [hp,Walk.edges_append],u,v,rfl,?_⟩
  have hs' := hs.mapLe ht
  rw [hp,Walk.mapLe_append] at hs'
  exact (inspect_step (l.mapLe ht) (ht he) (r.mapLe ht) hs'
    (by simpa only [hp,Walk.length_append,Walk.length_cons,Walk.length_mapLe] using hl) h).1 rfl

end PathPrinting.Blocks.Inspection
