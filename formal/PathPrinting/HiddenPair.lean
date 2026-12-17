module

public import PathPrinting.Adversary
public import Mathlib.Data.Fintype.Pi

@[expose] public section
namespace PathPrinting.Hidden

abbrev Tape (m b : ℕ) := Fin m → Bool × Fin b
abbrev Site (m b : ℕ) := Fin m × Fin b
abbrev Pair (m b : ℕ) := Tape m b × Site m b

variable {m b : ℕ} {I A : Type}

def peek (x : Tape m b) (a : Site m b) : Option Bool :=
  if (x a.1).2 = a.2 then some (x a.1).1 else none

/-- A physical address can read one fixed logical site. Any number of
addresses may use the same site, and constant answers need no site. -/
structure Local (O : Tape m b → I → A) where
  site : I → Option (Site m b)
  agree : ∀ x y i, (site i).bind (peek x) = (site i).bind (peek y) → O x i = O y i

/-- Resample from *all* b positions, including the old position.
This keeps the pair space a product, including for b = 1. -/
def move (z : Pair m b) : Tape m b :=
  Function.update z.1 z.2.1 (!(z.1 z.2.1).1,z.2.2)

def old (z : Pair m b) : Site m b := (z.2.1,(z.1 z.2.1).2)

theorem move_at (z : Pair m b) :
    move z z.2.1 = (!(z.1 z.2.1).1,z.2.2) := by simp [move]

theorem move_back (z : Pair m b) : move (move z,old z) = z.1 := by
  funext i
  by_cases h : i = z.2.1
  · subst i
    simp [move,old]
  · simp [move,old,h]

def swap (m b : ℕ) : Pair m b ≃ Pair m b :=
  Function.Involutive.toPerm (fun z => (move z,old z)) (by
    intro z
    exact Prod.ext (move_back z) (by simp [old,move_at]))

theorem sum_swap (f : Tape m b → Site m b → ℝ) :
    ∑ z : Pair m b, f (move z) (old z) = ∑ z : Pair m b, f z.1 z.2 :=
  (swap m b).sum_comp (fun z => f z.1 z.2)

theorem Local.cover {O : Tape m b → I → A} (p : Local O) (z : Pair m b) (i : I)
    (h : O z.1 i ≠ O (move z) i) : p.site i = some z.2 ∨ p.site i = some (old z) := by
  by_contra! hh
  apply h
  apply p.agree
  cases he : p.site i with
  | none => rfl
  | some a =>
    by_cases hj : a.1 = z.2.1
    · have h₁ : (z.1 z.2.1).2 ≠ a.2 := fun e => hh.2 (he.trans
        (congrArg some (Prod.ext hj e.symm)))
      have h₂ : z.2.2 ≠ a.2 := fun e => hh.1 (he.trans
        (congrArg some (Prod.ext hj e.symm)))
      simp [peek,hj,move_at,h₁,h₂]
    · simp [peek,move,hj]

end PathPrinting.Hidden
