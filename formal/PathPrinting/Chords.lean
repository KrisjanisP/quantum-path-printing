module

public import PathPrinting.TorusFourier
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace PathPrinting.SeedWalk

variable {u : ℕ}

def chord {m : ℕ} [NeZero m] (a : ZMod m) := ‖ZMod.stdAddChar a - 1‖

def skew (k : ℕ) (p : Torus u) : Torus u := (p.1, p.2 + k • p.1)

def cone (u : ℕ) : Finset (Torus u) := by
  classical
  exact Finset.univ.filter fun p =>
    0 < chord p.1 ∧ chord p.1 ≤ 1/10 ∧ chord p.2 ≤ chord p.1

def sector (u : ℕ) : Finset (Torus u) := by
  classical
  exact Finset.univ.filter fun p => chord p.1 < chord p.2

lemma skew_inj (k : ℕ) : Function.Injective (skew (u := u) k) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [skew, Prod.mk.injEq] at h
  obtain ⟨rfl,h⟩ := h
  exact Prod.ext rfl (add_right_cancel h)

lemma skew_add (j k : ℕ) (p : Torus u) : skew (j+k) p = skew j (skew k p) := by
  simp only [skew, add_smul,add_assoc,add_comm (j • p.1)]

end PathPrinting.SeedWalk
