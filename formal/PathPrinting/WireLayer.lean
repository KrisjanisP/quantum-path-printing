module

public import PathPrinting.WireSwitch
public import PathPrinting.WireDigits
public import PathPrinting.WireHadamard
public import PathPrinting.UnitaryStage

@[expose] public section
noncomputable section
namespace PathPrinting.Ripple
open Comparison
variable {b : ℕ} {H : Type} [NormedAddCommGroup H]

theorem inject_clean (x : Pair b → H) (j : Fin (2^b)) (s : Fin (b+1) → Bool) (t : Bool) :
    inject (clean b) x (j,s,t) = if s = (fun _ => false) then x (j,t) else 0 := by
  by_cases hs : s = (fun _ => false)
  · subst s
    rw [ite_eq_left rfl]
    exact inject_apply (clean b) x (j,t)
  · have hn : ¬∃ i, clean b i = (j,s,t) := by
      rintro ⟨i,hi⟩
      exact hs (congrArg (fun y : Label b => y.2.1) hi.symm)
    rw [ite_eq_right hs,inject,Function.extend_apply' _ _ _ hn]

theorem load_apply (x : Fin (2^b) → H) (j : Fin (2^b)) (s : Fin (b+1) → Bool) (t : Bool) :
    load x (j,s,t) = if s = (fun _ => false) then (if t then 0 else x j) else 0 := by
  rw [load,inject_clean,idle]

theorem load_zero : load (0 : Fin (2^b) → H) = 0 := by
  funext ⟨j,s,t⟩
  simp [load_apply]

variable [InnerProductSpace ℝ H]

/-- Apply the same one-bit gates on all spectator slices. -/
def rotate (l : List (Fin b)) (x : Label b → H) : Label b → H :=
  fun y => l.foldl (fun w i => wireH b i w) (fun j => x (j,y.2)) y.1

theorem rotate_load (x : Fin (2^b) → H) :
    rotate (wires b) (load x) = load (spread b x) := by
  funext ⟨j,s,t⟩
  change serialH b (fun i => load x (i,s,t)) j = _
  rw [serialH_eq]
  by_cases hs : s = (fun _ => false) <;> cases t <;> simp [load_apply,hs,spread]

def sandwich (l : List (Fin b)) (p : Code b) (r : ℕ) (U : H →L[ℝ] H) (x : Label b → H) :=
  rotate l (select p r U (rotate l x))

theorem sandwich_eq {m : ℕ} (hm : m < 2^b) (k : ℕ) (U : H →L[ℝ] H)
    (x : Fin (2^b) → H) :
    sandwich (wires b) (program b (borrow m)) (2^k) U (load x) =
      load (layer b m k U x) := by
  rw [sandwich,rotate_load,select_eq hm,rotate_load]
  rfl

end PathPrinting.Ripple
