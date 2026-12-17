module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace PathPrinting.SeedWalk

abbrev Torus (u : ℕ) := ZMod (2^u) × ZMod (2^u)
abbrev Coin := Bool × Fin 4 × Bool

def forward (u : ℕ) (d : Fin 4) : Equiv.Perm (Torus u) :=
  if d.val = 0 then
    { toFun := fun p => (p.1+1,p.2)
      invFun := fun p => (p.1-1,p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  else if d.val = 1 then
    { toFun := fun p => (p.1,p.2+1)
      invFun := fun p => (p.1,p.2-1)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  else if d.val = 2 then
    { toFun := fun p => (p.1+p.2,p.2)
      invFun := fun p => (p.1-p.2,p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  else
    { toFun := fun p => (p.1,p.2+p.1)
      invFun := fun p => (p.1,p.2-p.1)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }

def command (u : ℕ) (d : Coin) : Equiv.Perm (Torus u) :=
  if d.1 then (if d.2.2 then forward u d.2.1 else (forward u d.2.1).symm)
  else Equiv.refl _

theorem inverse_command (u : ℕ) (a : Bool) (b : Fin 4) (c : Bool) :
    (command u (a,b,c)).symm = command u (a,b,!c) := by
  cases a <;> cases c <;> simp [command]

theorem word_card (u stride L : ℕ) :
    Fintype.card (Torus u × (Fin L → Fin stride → Coin)) = 2^(2*u+4*stride*L) := by
  simp [Torus, Coin, Fintype.card_prod, ZMod.card]
  change 2^u * 2^u * (((2:ℕ)^4)^stride)^L = _
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  ring

end PathPrinting.SeedWalk
