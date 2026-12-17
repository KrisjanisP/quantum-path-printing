module

public import PathPrinting.Exit

@[expose] public section

namespace PathPrinting.Traversal

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A finite binary decomposition of a walk at selected exit edges. -/
inductive Plan : {x y : V} → G.Walk x y → Type _
  | nil (x : V) : Plan (Walk.nil : G.Walk x x)
  | split {x u v y : V} (p : G.Walk x u) (h : G.Adj u v)
      (q : G.Walk v y) : Plan p → Plan q → Plan (p.append (Walk.cons h q))

namespace Plan

def height : {x y : V} → {w : G.Walk x y} → Plan w → Nat
  | _, _, _, .nil _ => 0
  | _, _, _, .split _ _ _ l r => max (height l) (height r) + 1

def cost : {x y : V} → {w : G.Walk x y} → Plan w → Nat
  | _, _, _, .nil _ => 1
  | _, _, _, .split _ _ _ l r => cost l + cost r + 2

/-- Each edge contributes exactly three transitions and the final leaf one. -/
theorem cost_eq {x y : V} {w : G.Walk x y} (p : Plan w) :
    p.cost = 3 * w.length + 1 := by
  induction p with
  | nil => simp [cost]
  | split p h q l r ihl ihr =>
      simp only [cost, Walk.length_append, Walk.length_cons] at *
      omega

/-- Every walk has a decomposition, without asserting any hierarchy properties. -/
def ofWalk : {x y : V} → (w : G.Walk x y) → Plan w
  | _, _, .nil => .nil _
  | _, _, .cons h q => .split .nil h q (.nil _) (ofWalk q)

end Plan

/-- Pending plans are mathematical specifications, not a compact encoding. -/
inductive Command (G : SimpleGraph V) where
  | plan {x y : V} {w : G.Walk x y} (p : Plan w)
  | emit (v : V)

abbrev Stack (G : SimpleGraph V) := List (Command G)
abbrev State (G : SimpleGraph V) := Stack G × List V

/-- One step reads only the top command and appends to the output. -/
inductive Step : State G → State G → Prop
  | nil (s : Stack G) (out : List V) (x : V) :
      Step (.plan (.nil x) :: s, out) (s, out)
  | split (s : Stack G) (out : List V) {x u v y : V}
      (p : G.Walk x u) (h : G.Adj u v) (q : G.Walk v y)
      (l : Plan p) (r : Plan q) :
      Step (.plan (.split p h q l r) :: s, out)
        (.plan l :: .emit v :: .plan r :: s, out)
  | emit (s : Stack G) (out : List V) (v : V) :
      Step (.emit v :: s, out) (s, out ++ [v])

/-- Exactly n steps, with every pending-stack length bounded by b. -/
inductive Runs (b : Nat) : Nat → State G → State G → Prop
  | done (a : State G) (ha : a.1.length ≤ b) : Runs b 0 a a
  | next {n : Nat} {a c d : State G} (ha : a.1.length ≤ b)
      (step : Step a c) (rest : Runs b n c d) : Runs b (n+1) a d

namespace Runs

theorem mono {b c n : Nat} {a d : State G} (h : Runs b n a d) (hbc : b ≤ c) :
    Runs c n a d := by
  induction h with
  | done a ha => exact .done a (ha.trans hbc)
  | next ha hs hr ih => exact .next (ha.trans hbc) hs ih

theorem trans {b m n : Nat} {a c d : State G} (h : Runs b m a c)
    (k : Runs b n c d) : Runs b (m+n) a d := by
  induction h with
  | done => simpa using k
  | next ha hs hr ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Runs.next ha hs (ih k)

end Runs

/-- A plan executes above an arbitrary untouched suffix, appending precisely the
walk tail; the bound includes the suffix length at every intermediate step. -/
theorem execute {x y : V} {w : G.Walk x y} (p : Plan w)
    (s : Stack G) (out : List V) :
    Runs (s.length + (2 * p.height + 1)) p.cost
      (.plan p :: s, out) (s, out ++ w.support.tail) := by
  induction p generalizing s out with
  | nil x =>
      simpa [Plan.height, Plan.cost] using
        (Runs.next (b := s.length + 1) (by simp) (Step.nil s out x)
          (Runs.done (s, out) (by simp)))
  | @split x u v y p h q l r ihl ihr =>
      let b := s.length + (2 * (max l.height r.height + 1) + 1)
      have hl := ihl (.emit v :: .plan r :: s) out
      have hl' : Runs b l.cost
          (.plan l :: .emit v :: .plan r :: s, out)
          (.emit v :: .plan r :: s, out ++ p.support.tail) := by
        apply hl.mono
        dsimp [b] at *
        have := Nat.le_max_left l.height r.height
        omega
      have he : Runs b 1
          (.emit v :: .plan r :: s, out ++ p.support.tail)
          (.plan r :: s, (out ++ p.support.tail) ++ [v]) := by
        apply Runs.next (n := 0)
        · dsimp [b]; omega
        · exact Step.emit _ _ _
        · apply Runs.done; dsimp [b]; omega
      have hr := ihr s ((out ++ p.support.tail) ++ [v])
      have hr' : Runs b r.cost (.plan r :: s, (out ++ p.support.tail) ++ [v])
          (s, ((out ++ p.support.tail) ++ [v]) ++ q.support.tail) := by
        apply hr.mono
        dsimp [b]
        have := Nat.le_max_right l.height r.height
        omega
      have hall := hl'.trans (he.trans hr')
      have hs : Runs b 1 (.plan (.split p h q l r) :: s, out)
          (.plan l :: .emit v :: .plan r :: s, out) := by
        apply Runs.next (n := 0)
        · dsimp [b]; omega
        · exact Step.split _ _ _ _ _ _ _
        · apply Runs.done; dsimp [b]; omega
      have result := hs.trans hall
      have hc : 1 + (l.cost + (1 + r.cost)) = l.cost + r.cost + 2 := by omega
      rw [hc] at result
      simpa [b, Plan.height, Plan.cost, Walk.tail_support_append,
        Walk.support_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm, Nat.reduceAdd] using result

/-- Execute an internal plan and then emit the far endpoint of an exit. -/
theorem execute_exit {x u : V} {p : G.Walk x u} (plan : Plan p)
    (v : V) (s : Stack G) (out : List V) :
    Runs (s.length + (2 * plan.height + 2)) (plan.cost + 1)
      (.plan plan :: .emit v :: s, out)
      (s, out ++ (p.support.tail ++ [v])) := by
  have h := execute plan (.emit v :: s) out
  have he : Runs (s.length + (2 * plan.height + 2)) 1
      (.emit v :: s, out ++ p.support.tail)
      (s, (out ++ p.support.tail) ++ [v]) := by
    apply Runs.next (n := 0)
    · simp only [List.length_cons]; omega
    · exact Step.emit _ _ _
    · apply Runs.done; simp only; omega
  have h' : Runs (s.length + (2 * plan.height + 2)) plan.cost
      (.plan plan :: .emit v :: s, out)
      (.emit v :: s, out ++ p.support.tail) := by
    apply h.mono
    simp only [List.length_cons]; omega
  simpa [List.append_assoc] using h'.trans he

/-- Each transition is independent of the already-written output. -/
theorem Step.withPrefix {a b : Stack G} {out out' : List V}
    (h : Step (a, out) (b, out')) (pre : List V) :
    Step (a, pre ++ out) (b, pre ++ out') := by
  cases h with
  | nil => exact Step.nil _ _ _
  | split => exact Step.split _ _ _ _ _ _ _
  | emit => simpa [List.append_assoc] using (Step.emit (G := G) _ (pre ++ out) _)

/-- Starting after the initial vertex prints the support in path order. -/
theorem execute_path {x y : V} {w : G.Walk x y} (p : Plan w)
    (hp : w.IsPath) :
    Runs (2 * p.height + 1) p.cost (.plan p :: [], [x]) ([], w.support) ∧
      w.support.Nodup := by
  constructor
  · have h := execute p [] [x]
    have hw : [x] ++ w.support.tail = w.support := by
      cases w <;> simp [Walk.support_cons]
    simpa [hw] using h
  · exact (Walk.isPath_def w).mp hp

/-- A tag and a target beyond the same forest exit have the same internal
path, so the same planned run prints their common prefix through the exit.
Reachability beyond the deleted edge is an explicit hypothesis for each. -/
theorem common_exit_prefix (hG : G.IsAcyclic) {D : Set V} {u v x tag target : V}
    (hu : u ∈ D) (hv : v ∉ D) (hx : x ∈ D) (huv : G.Adj u v)
    (hD : ∀ a ∈ D, ∀ b ∈ D, ∃ w : G.Walk a b, ∀ z ∈ w.support, z ∈ D)
    (htag : (G.deleteEdges {s(u, v)}).Reachable v tag)
    (htarget : (G.deleteEdges {s(u, v)}).Reachable v target)
    (wt : G.Walk x tag) (hwt : wt.IsPath)
    (wa : G.Walk x target) (hwa : wa.IsPath) :
    ∃ (p : G.Walk x u) (q1 : G.Walk v tag) (q2 : G.Walk v target),
      p.IsPath ∧ (∀ z ∈ p.support, z ∈ D) ∧ q1.IsPath ∧ q2.IsPath ∧
      wt = p.append (Walk.cons huv q1) ∧ wa = p.append (Walk.cons huv q2) ∧
      ∀ (plan : Plan p) (s : Stack G) (out : List V),
        Runs (s.length + (2 * plan.height + 2)) (plan.cost + 1)
          (.plan plan :: .emit v :: s, out)
          (s, out ++ (p.support.tail ++ [v])) := by
  obtain ⟨p1, q1, hp1, hp1D, hq1, hw1⟩ :=
    Forest.path_first_exit hG hu hv hx huv hD htag wt hwt
  obtain ⟨p2, q2, hp2, _, hq2, hw2⟩ :=
    Forest.path_first_exit hG hu hv hx huv hD htarget wa hwa
  have heq : p1 = p2 :=
    Subtype.mk.inj (hG.subsingleton_path x u |>.elim ⟨p1, hp1⟩ ⟨p2, hp2⟩)
  subst p2
  exact ⟨p1, q1, q2, hp1, hp1D, hq1, hq2, hw1, hw2, fun plan s out => execute_exit plan v s out⟩

end PathPrinting.Traversal
