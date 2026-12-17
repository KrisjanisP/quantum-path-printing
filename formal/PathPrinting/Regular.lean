module

public import PathPrinting.Machine

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  {σ : Q.Seeds} {a b d : Q.Control r L} {out out' : List V} {ts ts' : List (ℕ × V)}

def Aligned (σ : Q.Seeds) (a : Q.Control r L) : Prop :=
  a.stamps = Q.stamps σ a.pin a.frames.length

namespace Calls
variable (C : Q.Calls r L)

/-- Proof annotations on the same deterministic steps. On return the
pin may move across a sibling boundary, but stays inside the parent. -/
inductive Regular (σ : Q.Seeds) :
    Q.Control r L → Q.Control r L → List V → List (ℕ × V) → Prop
  | done (a : Q.Control r L) : Regular σ a a [] []
  | more {a b d : Q.Control r L} {out head : List V} {ts : List (ℕ × V)}
      (step : C.step a = some (b,head))
      (aligned : Aligned σ a)
      (stay : (Q.graph σ a.pin (a.frames.length-1)).Reachable a.pin b.pin)
      (rest : Regular σ b d out ts) : Regular σ a d (head ++ out) (a.visit ++ ts)

variable {C}

theorem Regular.run (h : C.Regular σ a b out ts) : C.Run a b out ts := by
  induction h with
  | done => exact .done _
  | more step _ _ _ ih => exact .more step ih

theorem Regular.then_run (h : C.Regular σ a b out ts) (g : C.Regular σ b d out' ts') :
    C.Regular σ a d (out ++ out') (ts ++ ts') := by
  induction h with
  | done => exact g
  | more step ha hs _ ih => simpa only [List.append_assoc] using Regular.more step ha hs (ih g)

/-- Every run from this initial control is a prefix if the certified
execution ends in a state with no transition. -/
theorem Run.prefix (h : C.Run a b out ts) (full : C.Regular σ a d out' ts')
    (stop : C.step d = none) (endState : Aligned σ d) :
    C.Regular σ a b out ts ∧ ts <+: ts' ∧ Aligned σ b := by
  induction h generalizing ts' out' with
  | done a =>
    refine ⟨.done _,List.nil_prefix,?_⟩
    cases full with
    | done => exact endState
    | more _ ha => exact ha
  | @more a b y out head ts he _ ih =>
    cases full with
    | done => rw [stop] at he; contradiction
    | more step ha hs rest =>
      rw [he] at step
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj step)
      obtain ⟨reg,⟨tail,ht⟩,hal⟩ := ih rest
      exact ⟨.more he ha hs reg,⟨tail,by rw [List.append_assoc,ht]⟩,hal⟩

end Calls
end PathPrinting.Forest.CutPlan
