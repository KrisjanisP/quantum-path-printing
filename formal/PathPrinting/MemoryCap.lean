module

public import PathPrinting.RunSpace

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.CutPlan

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}

structure Limits where
  stamp : ℕ
  frame : ℕ
  size : ℕ

def Control.image (a : Q.Control r L) (lim : Limits) :=
  putArray lim.stamp a.stamps ++ Frame.bits lim.frame a.frames

def Control.Fits (a : Q.Control r L) (lim : Limits) : Prop :=
  let d := getArray lim.stamp Q.L (a.image lim)
  a.frames.length ≤ Q.m ∧ (a.image lim).length ≤ lim.size ∧
    d.1 = a.stamps ∧ Frame.read r L lim.frame a.frames.length d.2 = some (a.frames, [])

namespace Calls

variable (C : Q.Calls r L)

def safeStep (lim : Limits) (B : ℕ) (write : Bool) (x : Q.Control r L) (n : ℕ) :
    Option (Q.Control r L × ℕ × List V) := by
  classical
  exact if x.Fits lim then
    (C.guardStep B write x n).bind fun (y, m, out) =>
      if y.Fits lim then some (y, m, out) else none
  else none

theorem safeStep_iff {lim : Limits} {B : ℕ} {write : Bool}
    {x y : Q.Control r L} {n m : ℕ} {out : List V} :
    C.safeStep lim B write x n = some (y, m, out) ↔
      x.Fits lim ∧ C.guardStep B write x n = some (y, m, out) ∧ y.Fits lim := by
  classical
  simp only [safeStep]
  split <;> rename_i hx
  · cases h : C.guardStep B write x n with
    | none => simp
    | some v =>
      rcases v with ⟨z, k, os⟩
      by_cases hz : z.Fits lim <;> simp [hx, hz] <;> rintro rfl rfl rfl <;> assumption
  · simp [hx]

theorem safeStep_bound {lim : Limits} {B : ℕ} {write : Bool}
    {x y : Q.Control r L} {n m : ℕ} {out : List V}
    (h : C.safeStep lim B write x n = some (y, m, out)) :
    y.Fits lim ∧ m ≤ B := by
  obtain ⟨_, hs, hy⟩ := (C.safeStep_iff).mp h
  refine ⟨hy, ?_⟩
  simp only [guardStep] at hs
  split at hs
  · rename_i hb
    cases hstep : C.step x with
    | none => simp [hstep] at hs
    | some v =>
      rcases v with ⟨z, os⟩
      simp [hstep] at hs
      obtain ⟨_, rfl, _⟩ := hs
      exact hb
  · simp at hs

inductive Bounded (lim : Limits) (B : ℕ) (write : Bool) :
    Q.Control r L → ℕ → Q.Control r L → ℕ → List V → List (ℕ × V) → Prop
  | done (a n) (fits : a.Fits lim) : Bounded lim B write a n a n [] []
  | more {a b d n m k out head ts}
      (step : C.safeStep lim B write a n = some (b, m, head))
      (rest : Bounded lim B write b m d k out ts) :
      Bounded lim B write a n d k (head ++ out) (a.visit ++ ts)

theorem Guarded.bound {lim : Limits} {B : ℕ} {write : Bool}
    {a b : Q.Control r L} {n m : ℕ} {out : List V} {ts : List (ℕ × V)}
    (h : C.Guarded B write a n b m out ts)
    (fits : ∀ u k o us, C.Guarded B write a n u k o us → u.Fits lim) :
    C.Bounded lim B write a n b m out ts := by
  induction h with
  | done a n => exact Bounded.done a n (fits a n [] [] (Guarded.done a n))
  | @more a b d n m k out head ts step rest ih =>
    have ha := fits a n [] [] (Guarded.done a n)
    have hb := fits b m head a.visit (by simpa using Guarded.more step (Guarded.done b m))
    have hr := ih (fun u k o us run => fits u k (head ++ o) (a.visit ++ us) (Guarded.more step run))
    exact Bounded.more ((C.safeStep_iff).mpr ⟨ha, step, hb⟩) hr

theorem Bounded.erase {lim : Limits} {B : ℕ} {write : Bool}
    {a b : Q.Control r L} {n m : ℕ} {out : List V} {ts : List (ℕ × V)}
    (h : C.Bounded lim B write a n b m out ts) :
    C.Guarded B write a n b m out ts := by
  induction h with
  | done a n _ => exact Guarded.done a n
  | more step rest ih => exact Guarded.more ((C.safeStep_iff).mp step).2.1 ih

theorem Bounded.fits {C : Q.Calls r L} {lim : Limits} {B : ℕ} {write : Bool}
    {a b : Q.Control r L} {n m : ℕ} {out : List V} {ts : List (ℕ × V)}
    (h : C.Bounded lim B write a n b m out ts) : b.Fits lim := by
  induction h with
  | done _ _ fits => exact fits
  | more _ _ ih => exact ih

end Calls
end PathPrinting.Forest.CutPlan
