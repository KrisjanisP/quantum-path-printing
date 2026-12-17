module

public import PathPrinting.Journal
public import PathPrinting.Regular

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Calls

open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  (C : Q.Calls r L) (σ : Q.Seeds)

/-- This expression is only evaluated as a controller operation at
nonleaves. The proof log can complete it mathematically at a leaf. -/
def choiceAt (u : Row V r L) :=
  C.code u.1 (Q.stamps σ u.2 u.1.length) u.2

/-- Each suspended frame is attached to an earlier entry. Its original
pin can differ from the current pin. The stored count is positive, and
the entire tail agrees with the stack at that entry. -/
inductive Spine (rows : List (Row V r L)) : V → Stack r L → Prop
  | nil (x : V) : Spine rows x []
  | cons {u z : V} {s : Stack r L} {n : ℕ}
      (prev : Spine rows u s) (mem : (s,u) ∈ rows)
      (near : (Q.graph σ u s.length).Reachable u z)
      (lo : 0 < n) (hi : n ≤ 1 + Q.L*Q.N^16) :
      Spine rows z (⟨n,C.choiceAt σ (s,u)⟩ :: s)

def Recorded (rows : List (Row V r L)) :=
  ∀ a ∈ rows, C.Spine σ rows a.2 a.1

variable {C σ} {rows more : List (Row V r L)} {x z : V} {s : Stack r L}

theorem Spine.mono (h : C.Spine σ rows x s) (hm : rows ⊆ more) : C.Spine σ more x s := by
  induction h with
  | nil => exact .nil _
  | cons _ mem near lo hi ih => exact .cons ih (hm mem) near lo hi

theorem Spine.move (h : C.Spine σ rows x s) (hz : (Q.graph σ x s.length).Reachable x z) :
    C.Spine σ rows z s := by
  cases h with
  | nil => exact .nil _
  | @cons u _ t n prev mem near lo hi =>
    have h' := hz.mono (Q.graph_step σ x t.length)
    rw [← Q.graph_eq σ _ near] at h'
    exact .cons prev mem (near.trans h') lo hi

theorem Spine.pop {a : Frame r L} (h : C.Spine σ rows x (a :: s)) : C.Spine σ rows x s := by
  cases h with
  | cons prev _ near => exact prev.move near

theorem Spine.cross {n : ℕ} {a : Option (Direction.Code r L)}
    (h : C.Spine σ rows x (⟨n+2,a⟩ :: s))
    (hz : (Q.graph σ x s.length).Reachable x z) :
    C.Spine σ rows z (⟨n+1,a⟩ :: s) := by
  cases h with
  | cons prev mem near lo hi =>
    rw [← Q.graph_eq σ _ near] at hz
    exact .cons prev mem (near.trans hz) (by omega) (by omega)

end PathPrinting.Forest.CutPlan.Calls
