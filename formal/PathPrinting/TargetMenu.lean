module

public import PathPrinting.TaskShape

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph

inductive TargetMenu (V : Type) (r : ℕ)
  | blank
  | only (x : V)
  | forward (f : V ↪ Hash.Bits r) (seed : Hash.Seed r) (j : Fin (r+1))
      (bound : Fin (2^r+1))
  | bucket (f : V ↪ Hash.Bits r) (seed : Hash.Seed r) (j : Fin (r+1))
      (k : Fin (2^r)) (except : Option (Fin (2^r))) (bound : Fin (2^r+1))

def TargetMenu.test {V : Type} {r : ℕ} (c : V → ℕ) : TargetMenu V r → V → Bool
  | .blank, _ => false
  | .only x, y => by classical exact decide (y = x)
  | .forward f seed j bound, y => decide ((bucketAt f c seed j y).val < bound.val)
  | .bucket f seed j k except bound, y =>
      decide ((bucketAt f c seed j y).val = k.val ∧ some (byRank f y) ≠ except ∧
        (byRank f y).val < bound.val)

def Search.TaskShape.menu {V : Type} [Fintype V] {F : SimpleGraph V} {A : Search F}
    {r : ℕ} {q : LabelTask V r} {f : V ↪ Hash.Bits r} (h : A.TaskShape f q) (b : Fin (2^r+1)) :
    TargetMenu V r :=
  match h with
  | .forward _ _ seed j => .forward f seed j b
  | .empty _ _ => .blank
  | .lookup seed j k =>
      if hk : k < 2^r then .bucket f seed j ⟨k, hk⟩ none b else .blank
  | .exceptRank seed j k z => .bucket f seed j k (some z) b

theorem Search.TaskShape.menu_iff {V : Type} [Fintype V] {F : SimpleGraph V}
    {A : Search F} {r : ℕ} {q : LabelTask V r} {f : V ↪ Hash.Bits r} (h : A.TaskShape f q)
    (b : Fin (2^r+1)) (x : V) :
    (h.menu b).test A.c x = true ↔ x ∈ below q.label q.target b := by
  cases h with
  | forward => simp [Search.TaskShape.menu, TargetMenu.test, below]
  | empty => simp [Search.TaskShape.menu, TargetMenu.test, below]
  | lookup seed j k =>
      by_cases hk : k < 2^r
      · simp [Search.TaskShape.menu, TargetMenu.test, below, hk]
      · have hn : (bucketAt f A.c seed j x).val ≠ k := by
          intro he
          exact hk (he ▸ (bucketAt f A.c seed j x).isLt)
        simp [Search.TaskShape.menu, TargetMenu.test, below, hk, hn]
  | exceptRank =>
      simp [Search.TaskShape.menu, TargetMenu.test, below, Fin.ext_iff, and_assoc]

end PathPrinting.Forest
