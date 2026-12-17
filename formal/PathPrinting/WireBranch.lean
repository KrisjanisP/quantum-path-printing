module

public import PathPrinting.WireLayer
public import PathPrinting.UnitaryFlags

@[expose] public section
noncomputable section
namespace PathPrinting.Ripple
open Comparison
variable {b k : ℕ} {H : Type} [NormedAddCommGroup H]

/-- Direct the copy gate to the flag instead of the walk control.
This only relabels taps, keeping the same carry locations. -/
def mark (p : Code b) (x : Bool → Label b → H) (q : Bool) (y : Label b) :=
  p.wave (fun z => x z.2.2 (z.1,z.2.1,y.2.2)) (y.1,y.2.1,q)

theorem mark_eq (x : Bool → Fin (2^b) → H) (q : Bool) :
    mark (program b nonzero) (fun a => load (x a)) q =
      load (fun j => x (q ^^ decide (j ≠ 0)) j) := by
  funext ⟨j,s,t⟩
  let v : Pair b → H := fun y => if t then 0 else x y.2 y.1
  have hv : (fun z : Label b => load (x z.2.2) (z.1,z.2.1,t)) = inject (clean b) v := by
    funext ⟨i,a,r⟩
    rw [load_apply,inject_clean]
  change (program b nonzero).wave (fun z => load (x z.2.2) (z.1,z.2.1,t)) (j,s,q) = _
  rw [hv,nonzero_wave,inject_clean,load_apply]
  rfl

/-- The two comparison scans share their code. `turns` counts
primitive controlled uses of the walk, including the identity branch. -/
structure Stage (b : ℕ) where
  rotations : List (Fin b)
  test : Code b
  turns : ℕ
  tag : Code b

def stage (b m k : ℕ) : Stage b :=
  ⟨wires b,program b (borrow m),2^k,program b nonzero⟩

abbrev Frame (b k : ℕ) (H : Type) := (Fin k → Bool) → Label b → H

def liftFrame (x : Wave b k H) : Frame b k H := fun f => load (x f)

variable [InnerProductSpace ℝ H]

def Stage.run (p : Stage b) (U : H →L[ℝ] H) (x : Frame b (k+1) H) (q : Bool) :
    Frame b k H := fun f =>
  mark p.tag (fun a => sandwich p.rotations p.test p.turns U (x (Fin.cons a f))) q

theorem stage_eq {m : ℕ} (hm : m < 2^b) (k : ℕ) (U : H →L[ℝ] H)
    (x : Wave b (k+1) H) (q : Bool) :
    (stage b m k).run U (liftFrame x) q = liftFrame (branch b m k U q x) := by
  funext f
  simp only [Stage.run,stage,liftFrame,sandwich_eq hm]
  exact mark_eq (fun a => layer b m k U (x (Fin.cons a f))) q

end PathPrinting.Ripple
