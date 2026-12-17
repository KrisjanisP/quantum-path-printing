module

public import PathPrinting.ArborRowTrial
public import PathPrinting.ArborRowMinus

@[expose] public section
namespace PathPrinting.Bits.Schedule
open Tile BitVec

variable {S : Type} {w : ℕ}

def subtractStep (w i : ℕ) : Schedule w :=
  ((dividend w i).seq (minus w 2)).seq (remainderRow w)

def quotient (w : ℕ) : Schedule w :=
  ((row [lit 0,lit 0,copy 0,copy 1]).seq
    (descending w (w+5) (subtractStep w))).seq (row [copy 1])

theorem quotient_len (w : ℕ) : (quotient w).len = (w+5)*w+2 := by
  change 1 + w*(w+5) + 1 = _
  rw [Nat.mul_comm]
  omega

theorem subtract_runs (hw : 0 < w) (x y r q : Word S w) (m : ℕ) :
    (subtractStep w m).Runs [r,q,x,y]
      [residual y (trial x r m),pushBit y (trial x r m) q,x,y] :=
  ((dividend_runs x y r q m).seq (minus_runs hw (trial x r m) y [q,x] le_rfl)).seq
    (remainder_runs x y (trial x r m) q hw)

private theorem division (hw : 0 < w) (x y r q : Word S w) (m j : ℕ) :
    ((descending m (w+5) (subtractStep w)).seq (row [copy 1])).Runs [r,q,x,y]
      [fun s => (divRec m ⟨x s,y s⟩ ⟨m,j,q s,r s⟩).q] := by
  induction m generalizing r q j with
  | zero =>
    have hi : (descending 0 (w+5) (subtractStep w)).Runs [r,q,x,y] [r,q,x,y] := by
      intro s; simp [program,descending,loop,Program.run]
    simp only [divRec_zero]
    exact hi.seq (row_runs (.cons (copy_writes ⟨by decide,rfl⟩) .nil))
  | succ m ih =>
    have hl : (subtractStep w m).len = w+5 := by
      change 1 + (minus w 2).len + 1 = _
      rw [minus_len]; omega
    have hx := (subtract_runs hw x y r q m).seq
      (ih (residual y (trial x r m)) (pushBit y (trial x r m) q) (j+1))
    simp only [divRec_succ,divide_step x y r q]
    intro s
    have h := hx s
    rw [seq_program,descending_succ m (w+5) (subtractStep w) hl,List.append_assoc]
    rwa [seq_program,seq_program] at h

theorem quotient_runs (hw : 0 < w) (x y : Word S w) (hy : ∀ s, 0 < y s) :
    (quotient w).Runs [x,y] [fun s => x s / y s] := by
  let z : Word S w := fun _ => 0
  have hi : (row [lit 0,lit 0,copy 0,copy 1]).Runs [x,y] [z,z,x,y] :=
    row_runs (.cons (lit_writes _ _) (.cons (lit_writes _ _)
      (.cons (copy_writes ⟨by decide,rfl⟩) (.cons (copy_writes ⟨by decide,rfl⟩) .nil))))
  have he : (fun s => x s / y s) =
      (fun s => (divRec w ⟨x s,y s⟩ ⟨w,0,z s,z s⟩).q) := funext fun s =>
    BitVec.udiv_eq_divRec (hy s)
  rw [he]
  have h := hi.seq (division hw x y z z w 0)
  intro s
  have ht := h s
  rw [quotient,seq_program,seq_program,List.append_assoc]
  rwa [seq_program,seq_program] at ht

end PathPrinting.Bits.Schedule
