module

public import PathPrinting.ArborFoldCheck

@[expose] public section
namespace PathPrinting.Physical.LocalBit

variable {r : ℕ}

def hashWord {r : ℕ} (x : Hash.Bits r) : Fin r → Bool :=
  fun i => decide (x i ≠ 0)

def tapDst : Hash.Tap r → Fin r
  | .translate i => i
  | .product i _ => i

/-- A translation uses no input wire. -/
def tapSrc : Hash.Tap r → Option (Fin r)
  | .translate _ => none
  | .product _ j => some j

def tapFlag (s : Hash.Seed r) : Hash.Tap r → Bool
  | .translate i => decide (s.2 i ≠ 0)
  | .product i j => decide (s.1 ⟨i.val + (r-1-j.val), by omega⟩ ≠ 0)

private theorem zmod_xor (a b : ZMod 2) :
    decide (a+b ≠ 0) = (decide (a ≠ 0) ^^ decide (b ≠ 0)) := by
  fin_cases a <;> fin_cases b <;> decide

private theorem zmod_and (a b : ZMod 2) :
    decide (a*b ≠ 0) = (decide (a ≠ 0) && decide (b ≠ 0)) := by
  fin_cases a <;> fin_cases b <;> decide

theorem hashWord_contribution (t : Hash.Tap r) (s : Hash.Seed r) (x y : Hash.Bits r) :
    hashWord (y + Hash.contribution t s x) =
      Function.update (hashWord y) (tapDst t)
        (hashWord y (tapDst t) ^^ (tapFlag s t && ((tapSrc t).map (hashWord x)).getD true)) := by
  funext k
  cases t with
  | translate i =>
    by_cases h : k = i
    · subst k
      simp only [tapDst, Function.update_self, hashWord, Pi.add_apply, Hash.contribution,
        ite_true, zmod_xor]
      exact congrArg (fun b => decide (y i ≠ 0) ^^ b) (Bool.and_true _).symm
    · simp [hashWord, Pi.add_apply, Hash.contribution, tapDst, h]
  | product i j =>
    by_cases h : k = i
    · subst k
      simp only [tapDst, Function.update_self, hashWord, Pi.add_apply, Hash.contribution,
        ite_true, zmod_xor, zmod_and]
      rfl
    · simp [hashWord, Pi.add_apply, Hash.contribution, tapDst, h]

/-- The window skips `j+w` low bits and supplies zero above the input word. -/
def windowSrc (r j w : ℕ) (i : Fin (r+1)) : Option (Fin r) :=
  if h : j+w+i.val < r then some ⟨j+w+i.val,h⟩ else none

theorem window_bit (y : Hash.Bits r) (j w : ℕ) (i : Fin (r+1)) :
    (Hash.window y j w).val.testBit i.val = ((windowSrc r j w i).map (hashWord y)).getD false := by
  rw [Hash.window_tap]
  unfold windowSrc
  split <;> rfl

/-- Both views of a numbered vertex use the same low ID wires. -/
def idSrc (n : ℕ) (i : Fin (Forest.Direction.width n)) : Option (Fin (Nat.clog 2 n)) :=
  if h : i.val < Nat.clog 2 n then some ⟨i.val,h⟩ else none

private theorem id_bit (n : ℕ) (x : Forest.IdWord n) (i : Fin (Forest.Direction.width n)) :
    x.val.testBit i.val = ((idSrc n i).map (fun j => x.val.testBit j.val)).getD false := by
  unfold idSrc
  split
  · rfl
  · rename_i h
    exact Nat.testBit_lt_two_pow
      (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))

theorem vertexInput_bit (n : ℕ) (x : Forest.IdWord n) (i : Fin (Forest.Direction.width n)) :
    hashWord (Forest.vertexInput n x) i =
      ((idSrc n i).map (fun j => x.val.testBit j.val)).getD false :=
  (Forest.Beacon.vertex_bit n x i).trans (id_bit n x i)

theorem extend_bit (n : ℕ) (x : Forest.IdWord n) (i : Fin (Forest.Direction.width n)) :
    (Forest.Beacon.extend n x).val.testBit i.val =
      ((idSrc n i).map (fun j => x.val.testBit j.val)).getD false :=
  id_bit n x i

end PathPrinting.Physical.LocalBit
