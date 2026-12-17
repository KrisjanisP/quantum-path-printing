module

public import PathPrinting.BitCarry
public import PathPrinting.BitWord

@[expose] public section
namespace PathPrinting.Bits

open BitVec
variable {S : Type} {w : ℕ} (hw : 0 < w) (x y : Word S w)

private def trial (x r : Word S w) (m : ℕ) : Word S w :=
  fun s => (r s).shiftConcat ((x s).getLsbD m)

private def takeBit (r y : Word S w) : S → Bool := fun s => (y s).ule (r s)

private def residual (r y : Word S w) : Word S w :=
  fun s => if takeBit r y s then r s - y s else r s

private def pushBit (q r y : Word S w) : Word S w :=
  fun s => (q s).shiftConcat (takeBit r y s)

/-- In the unrolled divider the unread length and the output length
are fixed by the round. They are never functions of the input bits. -/
private theorem advance (m j : ℕ) (r q : Word S w) (s : S) :
    divSubtractShift ⟨x s,y s⟩ ⟨m+1,j,q s,r s⟩ =
      ⟨m,j+1,pushBit q (trial x r m) y s,residual (trial x r m) y s⟩ := by
  by_cases h : trial x r m s < y s
  · have hb : takeBit (trial x r m) y s = false := by
      simp [takeBit,ule_eq_decide,lt_def.mp h]
    simp only [divSubtractShift,Nat.add_sub_cancel,pushBit,residual,hb,
      Bool.false_eq_true,↓reduceIte]
    exact ite_eq_left h
  · have hb : takeBit (trial x r m) y s = true := ule_iff_le.mpr (BitVec.not_lt.mp h)
    simp only [divSubtractShift,Nat.add_sub_cancel,pushBit,residual,hb,↓reduceIte]
    exact ite_eq_right h

include hw in
private theorem subtractRound (m : ℕ) (r q : Word S w) :
    let a := trial x r m
    Net 6 (w+5) [r,q,x,y] [residual a y,pushBit q a y,x,y] := by
  let a := trial x r m
  let b := takeBit a y
  let f : Word S w := fun s => a s - y s
  have h₁ : Net 6 1 [r,q,x,y] [a,y,q,x] := by
    refine .layer (by simp) (by simp) (.cons ?_ (.copy ?_))
    · exact Emit.shiftIn (x := r) (by simp) (Wire.bit (x := x) (by simp) m)
    · simp
  have h₂ : Net 6 (w+3) [a,y,q,x] [a,y,f,flag w b,q,x] :=
    (Net.minus hw a y).frame [q,x]
  have h₃ : Net 6 1 [a,y,f,flag w b,q,x] [residual a y,pushBit q a y,x,y] := by
    have hb : Wire [a,y,f,flag w b,q,x] b := Wire.flag hw (by simp)
    refine .layer (by simp) (by simp) (.cons ?_ (.cons ?_ (.copy ?_)))
    · exact Emit.choose (x := f) (y := a) hb (by simp) (by simp)
    · exact Emit.shiftIn (x := q) (by simp) hb
    · simp
  exact ((h₁.seq h₂).seq h₃).more (by omega)

include hw in
private theorem divideRounds (m j : ℕ) (r q : Word S w) :
    Net 6 ((w+5)*m+1) [r,q,x,y]
      [fun s => (divRec m ⟨x s,y s⟩ ⟨m,j,q s,r s⟩).q] := by
  induction m generalizing j r q with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,divRec_zero]
    exact .layer (by simp) (by simp) (.copy (by simp))
  | succ m ih =>
    simp only [divRec_succ,advance x y m j r q]
    exact ((subtractRound hw x y m r q).seq
      (ih (j+1) (residual (trial x r m) y) (pushBit q (trial x r m) y))).more
        (by rw [Nat.mul_succ]; omega)

include hw in
/-- Binary restoring division, with the input pair retained during
the rounds. The word-level specification is Lean's unsigned division. -/
theorem Net.quotient (hy : ∀ s, 0 < y s) :
    Net 6 ((w+5)*w+2) [x,y] [fun s => x s / y s] := by
  let z : Word S w := fun _ => 0
  have h₁ : Net 6 1 [x,y] [z,z,x,y] :=
    .layer (by simp) (by simp) (.cons (.const 0) (.cons (.const 0) (.copy (by simp))))
  have h := h₁.seq (divideRounds hw x y w 0 z z)
  have he : (fun s => x s / y s) =
      (fun s => (divRec w ⟨x s,y s⟩ ⟨w,0,z s,z s⟩).q) := by
    funext s
    exact BitVec.udiv_eq_divRec (hy s)
  rw [he]
  exact h.more (by omega)

end PathPrinting.Bits
