module

public import PathPrinting.ArborRowStep
public import PathPrinting.ArborShifts

@[expose] public section
namespace PathPrinting.Bits.immediate

variable {b : ℕ}

private theorem resetBuffer_eq (s : ClockIn b) :
    (fun ((j, k) : Pos 6 (width b)) =>
      if j.val = 0 then (clock b s).getLsbD k.val else false) = wordBuffer (clock b s) := by
  funext ⟨j, k⟩
  by_cases hj : j.val = 0
  · simp [wordBuffer, encode, hj]
  · have hlt : ¬ j.val < 1 := by omega
    simp [wordBuffer, encode, hj, hlt]

/-- The reset write for one slot and bit, without constructing the reset code. -/
def resetWrite (s : ClockIn b) (i : ℕ) : Option (Write 6 (width b)) :=
  if hi : i < 6 * width b then
    let j : Fin 6 := ⟨i / width b, (Nat.div_lt_iff_lt_mul (width_pos b)).2 hi⟩
    let k : Fin (width b) := ⟨i % width b, Nat.mod_lt _ (width_pos b)⟩
    let line := bootLine (fun (u, v) => if u.val = 0 then (clock b s).getLsbD v.val else false)
    some ⟨true, (j, k), line (j, k)⟩
  else none

theorem resetWrite_eq (s : ClockIn b) (i : ℕ) :
    resetWrite s i = (resetCode s)[i]? := by
  by_cases hi : i < 6 * width b
  · let j : Fin 6 := ⟨i / width b, (Nat.div_lt_iff_lt_mul (width_pos b)).2 hi⟩
    let k : Fin (width b) := ⟨i % width b, Nat.mod_lt _ (width_pos b)⟩
    have hindex : j.val * width b + k.val = i := by
      simpa only [j, k, Nat.mul_comm] using Nat.div_add_mod i (width b)
    have h := (bootLine (wordBuffer (clock b s))).issue_get true j k
    rw [hindex] at h
    rw [resetWrite, dite_eq_left hi, resetBuffer_eq, resetCode, h]
  · rw [resetWrite, dite_eq_right hi]
    exact (List.getElem?_eq_none ((resetCode_length s).trans_le (Nat.le_of_not_gt hi))).symm

/-- Reset the deck by executing the indexed constant writes. -/
def resetFast (s : ClockIn b) (a : Deck 6 (width b)) : Deck 6 (width b) :=
  (false, execute (resetWrite s) (6 * width b) a.2)

theorem resetFast_eq (s : ClockIn b) (a : Deck 6 (width b)) :
    resetFast s a = resetDeck s a := by
  rw [resetFast, resetDeck, ← resetCode_length s, execute_eq (resetWrite_eq s)]

end PathPrinting.Bits.immediate
