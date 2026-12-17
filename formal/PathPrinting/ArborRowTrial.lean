module

public import PathPrinting.ArborRowSet
public import PathPrinting.BitQuotient

@[expose] public section
namespace PathPrinting.Bits.Schedule
open Tile BitVec

variable {S : Type} {w : ℕ}

/-- In a high-to-low scan the first iteration uses index n and the rest
have exactly the same addresses as a scan of n bits. -/
def descending (n t : ℕ) (f : ℕ → Schedule w) :=
  loop n t (fun i => f (n-1-i))

theorem descending_succ (n t : ℕ) (f : ℕ → Schedule w) (ht : (f n).len = t) :
    (descending (n+1) t f).program = (f n).program ++ (descending n t f).program := by
  simp only [program,descending,loop,ht,Nat.succ_mul,Nat.add_sub_cancel]
  rw [Nat.add_comm (n*t) t,List.range_add,List.map_append,List.map_map]
  apply congrArg₂ List.append
  · apply List.map_congr_left
    intro i hi
    have h := List.mem_range.mp hi
    rw [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,Nat.sub_zero]
  · apply List.map_congr_left
    intro i hi
    have ht' : 0 < t := by
      have h := List.mem_range.mp hi
      by_contra! h'
      simp [show t = 0 by omega] at h
    simp only [Function.comp_apply,Nat.add_div_left _ ht',Nat.add_mod_left]
    rw [show n - (i/t+1) = n-1-i/t by omega]

variable (x y r q : Word S w) (m : ℕ)

def trial : Word S w := fun s => (r s).shiftConcat ((x s).getLsbD m)
def takeBit : S → Bool := fun s => (y s).ule (r s)
def residual : Word S w := fun s => if takeBit y r s then r s - y s else r s
def pushBit : Word S w := fun s => (q s).shiftConcat (takeBit y r s)

theorem divide_step (j : ℕ) (s : S) :
    divSubtractShift ⟨x s,y s⟩ ⟨m+1,j,q s,r s⟩ =
      ⟨m,j+1,pushBit y (trial x r m) q s,residual y (trial x r m) s⟩ := by
  by_cases h : trial x r m s < y s
  · have hb : takeBit y (trial x r m) s = false := by
      simp [takeBit,ule_eq_decide,lt_def.mp h]
    simp only [divSubtractShift,Nat.add_sub_cancel,pushBit,residual,hb,
      Bool.false_eq_true,↓reduceIte]
    exact ite_eq_left h
  · have hb : takeBit y (trial x r m) s = true := ule_iff_le.mpr (BitVec.not_lt.mp h)
    simp only [divSubtractShift,Nat.add_sub_cancel,pushBit,residual,hb,↓reduceIte]
    exact ite_eq_right h

def dividend (w m : ℕ) : Schedule w :=
  row [shiftIn 0 (src 2 m),copy 3,copy 1,copy 2]

def remainderRow (w : ℕ) : Schedule w :=
  row [Tile.choose (src 3 0) 2 0,shiftIn 4 (src 3 0),copy 5,copy 1]

theorem dividend_runs : (dividend w m).Runs [r,q,x,y] [trial x r m,y,q,x] :=
  row_runs (.cons (shiftIn_writes ⟨by decide,rfl⟩
    (src_eval (x := x) (A := [r,q,x,y]) ⟨by decide,rfl⟩ m))
    (.cons (copy_writes ⟨by decide,rfl⟩) (.cons (copy_writes ⟨by decide,rfl⟩)
      (.cons (copy_writes ⟨by decide,rfl⟩) .nil))))

theorem remainder_runs (hw : 0 < w) :
    (remainderRow w).Runs [r,y,fun s => r s - y s,flag w (takeBit y r),q,x]
      [residual y r,pushBit y r q,x,y] := by
  let A := [r,y,fun s => r s - y s,flag w (takeBit y r),q,x]
  have hh := flag_src (A := A) (j := 3) (u := takeBit y r) hw ⟨by decide,rfl⟩
  exact row_runs (.cons (choose_writes hh ⟨by decide,rfl⟩ ⟨by decide,rfl⟩)
    (.cons (shiftIn_writes ⟨by decide,rfl⟩ hh) (.cons (copy_writes ⟨by decide,rfl⟩)
      (.cons (copy_writes ⟨by decide,rfl⟩) .nil))))

end PathPrinting.Bits.Schedule
