module

public import PathPrinting.PolicyRead
public import PathPrinting.ReadoutLaw
public import PathPrinting.TargetMenu

@[expose] public section
noncomputable section
namespace PathPrinting.Forest
open Physical SimpleGraph
variable {V X : Type} [Fintype V] {G F : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a w r : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X} {A : Search F}

def Search.TaskShape.skip {q : LabelTask V r} {f : V ↪ Hash.Bits r} :
    A.TaskShape f q → Option (Sym2 V)
  | .forward u v _ _ => some s(u,v)
  | _ => none

theorem Site.task {u : ℕ} (l : Site (scheme p u a) c A)
    (hn : 4 ≤ Nat.clog 2 (Fintype.card V)) {q : LabelTask V r} {f : V ↪ Hash.Bits r}
    (h : A.TaskShape f q) :
    Adapter.Keeps G q.F (l.policy false h.skip).keep := by
  cases h with
  | forward => exact l.delete hn _
  | empty | lookup | exceptRank => exact l.keep hn

/-- The scale scan has no hierarchy word. Every subsequent address
uses the scale it saved, including the first root check of each retry. -/
inductive EdgeMenu (p : G.Walk s t) (a : ℕ) : Option ℕ → Type where
  | all : EdgeMenu p a none
  | filtered {u : ℕ} (D : (scheme p u a).Policy) : EdgeMenu p a (some u)

def EdgeMenu.keep : EdgeMenu p a T → V → V → Bool
  | .all => fun _ _ => true
  | .filtered D => D.keep

namespace ClockReading

def edges : ClockReading p a c T X μ w → EdgeMenu p a T
  | .scale .. => .all
  | .root _ _ _ h => .filtered (h.toSource.policy (fun _ => 0) none)
  | .test l (.inr (_,.inl (e,_,_))) => .filtered (l.removal e)
  | .test l _ => .filtered (l.policy false none)
  | .label l _ (.inr _) h => .filtered (l.policy false h.skip)
  | .label l _ (.inl _) _ => .filtered (l.policy false none)
  | .edge l _ => .filtered (l.policy false none)

def target : ClockReading p a c T X μ w → TargetMenu V (Direction.width (Fintype.card V))
  | .test _ (.inr (_,.inl (_,_,y))) => .only y
  | .label _ _ (.inr (_,j)) h => h.menu j
  | _ => .blank

theorem keeps (z : ClockReading p a c T X μ w)
    (hn : 4 ≤ Nat.clog 2 (Fintype.card V)) :
    Adapter.Keeps G z.readout.G z.edges.keep := by
  cases z with
  | scale => exact fun _ _ he => ⟨fun _ => he,fun _ => rfl⟩
  | root _ _ _ h => exact h.toSource.root
  | test l i =>
    rcases i with t | ⟨i,⟨e,x,y⟩ | ⟨j,f,x,y⟩⟩
    · exact l.keep hn
    · exact l.remove hn e
    · exact l.keep hn
  | label l q i h =>
    rcases i with t | ⟨i,j⟩
    · exact l.keep hn
    · exact l.task hn h
  | edge l _ => exact l.keep hn

theorem target_eq (z : ClockReading p a c T X μ w) :
    {x | z.target.test c x = true} = z.readout.target := by
  ext x
  cases z with
  | scale | root | edge => exact iff_of_false Bool.false_ne_true (Set.notMem_empty _)
  | test l i =>
    rcases i with t | ⟨i,⟨e,u,y⟩ | ⟨j,f,u,y⟩⟩
    · exact iff_of_false Bool.false_ne_true (Set.notMem_empty _)
    · change (TargetMenu.only (r := Direction.width (Fintype.card V)) y).test c x = true ↔ x = y
      simp [TargetMenu.test]
    · exact iff_of_false Bool.false_ne_true (Set.notMem_empty _)
  | @label _ F A l q i h =>
    rcases i with t | ⟨i,j⟩
    · exact iff_of_false Bool.false_ne_true (Set.notMem_empty _)
    · have hq := h.menu_iff j x
      rw [l.capacity] at hq
      exact hq

end ClockReading
end PathPrinting.Forest
