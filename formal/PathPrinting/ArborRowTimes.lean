module

public import PathPrinting.ArborRowAdd
public import PathPrinting.BitTimes

@[expose] public section
namespace PathPrinting.Bits.Schedule
open Tile

variable {S : Type} {w : ℕ}

def productStep (w i : ℕ) : Schedule w :=
  (row [copy 0,part 1 2 (i+1),copy 1,copy 2]).seq (add w 2)

def times (w : ℕ) : Schedule w :=
  ((row [part 0 1 0,copy 0,copy 1]).seq (loop w (w+3) (productStep w))).seq (row [copy 0])

theorem times_len (w : ℕ) : (times w).len = (w+3)*w+2 := by
  change 1 + w*(w+3) + 1 = _
  rw [Nat.mul_comm]
  omega

theorem times_runs (hw : 0 < w) (x y : Word S w) :
    (times w).Runs [x,y] [fun s => x s * y s] := by
  let A (i : ℕ) := [fun s => (x s).mulRec (y s) i,x,y]
  have hi : (row [part 0 1 0,copy 0,copy 1]).Runs [x,y] (A 0) := by
    have h := part_writes (A := [x,y]) (x := x) (y := y) (j := 0) (k := 1)
      ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ 0
    have hp : Writes (part 0 1 0) [x,y] (fun s => (x s).mulRec (y s) 0) := by
      simpa [BitVec.mulRec_zero_eq] using h
    exact row_runs (.cons hp (.cons (copy_writes ⟨by decide,rfl⟩)
      (.cons (copy_writes ⟨by decide,rfl⟩) .nil)))
  have hl := loop_runs w (w+3) (productStep w) A (by
    intro i _
    let z : Word S w := fun s => (x s).mulRec (y s) i
    let p : Word S w := fun s => if (y s).getLsbD (i+1) then x s <<< (i+1) else 0
    have hs : (row [copy 0,part 1 2 (i+1),copy 1,copy 2]).Runs (A i) [z,p,x,y] :=
      row_runs (.cons (copy_writes ⟨by decide,rfl⟩)
        (.cons (part_writes (x := x) (y := y) ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ _)
        (.cons (copy_writes ⟨by decide,rfl⟩) (.cons (copy_writes ⟨by decide,rfl⟩) .nil))))
    refine ⟨?_,hs.seq (add_runs hw z p [x,y] le_rfl)⟩
    change 1 + (add w 2).len = _
    rw [add_len]; omega)
  simp only [BitVec.mul_eq_mulRec]
  exact (hi.seq hl).seq (row_runs (.cons (copy_writes ⟨by decide,rfl⟩) .nil))

end PathPrinting.Bits.Schedule
