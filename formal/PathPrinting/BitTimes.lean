module

public import PathPrinting.BitCarry
public import PathPrinting.BitWord

@[expose] public section
namespace PathPrinting.Bits

variable {S : Type} {w : ℕ} (hw : 0 < w) (x y : Word S w)

include hw in
private theorem partialProducts (m : ℕ) :
    Net 6 ((w+3)*m+1) [x,y] [fun s => (x s).mulRec (y s) m,x,y] := by
  induction m with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,BitVec.mulRec_zero_eq]
    refine .layer (by simp) (by simp) (.cons ?_ (.copy (by simp)))
    simpa using Emit.part (A := [x,y]) (x := x) (y := y) (by simp) (by simp) 0
  | succ m ih =>
    let a : Word S w := fun s => (x s).mulRec (y s) m
    let p : Word S w := fun s => if (y s).getLsbD (m+1) then x s <<< (m+1) else 0
    have h₁ : Net 6 1 [a,x,y] [a,p,x,y] :=
      .layer (by simp) (by simp)
        (.cons (.copy (by simp)) (.cons
          (Emit.part (x := x) (y := y) (by simp) (by simp) (m+1)) (.copy (by simp))))
    have h₂ : Net 6 (w+2) [a,p,x,y] [fun s => a s + p s,x,y] :=
      (Net.add hw a p).frame [x,y]
    exact ((ih.seq h₁).seq h₂).more (by rw [Nat.mul_succ]; omega)

include hw in
/-- Multiply two w-bit unsigned words modulo `2^w`, including all
the layers that preserve the input bits for later partial products. -/
theorem Net.times :
    Net 6 ((w+3)*w+2) [x,y] [fun s => x s * y s] := by
  simp only [BitVec.mul_eq_mulRec]
  exact (partialProducts hw x y w).seq (.layer (by simp) (by simp) (.copy (by simp)))

end PathPrinting.Bits
