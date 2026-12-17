module

public import PathPrinting.SharedCells

@[expose] public section
namespace PathPrinting.Timer.Registers
variable {m b : ℕ} (s : Registers m b)

/-- The value `m+1` represents all operands above the public cap.
Compare against the residual time before forming an updated counter. -/
def operand (m w : ℕ) : Fin (m+2) := ⟨min w (m+1),by omega⟩

abbrev fits (w : ℕ) := (operand m w).val ≤ s.limit.val-s.now.val

def advance (w : ℕ) := s.set (s.now.val+(operand m w).val)

def descend (w : ℕ) := (s.advance 1).push (operand m w).val

theorem fits_iff (hs : s.now.val ≤ s.limit.val) (w : ℕ) :
    s.fits w ↔ s.now.val+w ≤ s.limit.val := by
  simp only [fits,operand]
  omega

theorem set_self : s.set s.now.val = s := by
  have : min s.now.val m = s.now.val := Nat.min_eq_left (by omega)
  simp [set,this]

theorem set_set (t u : ℕ) : (s.set t).set u = s.set u := rfl

theorem at_advance {w : ℕ} (hw : s.now.val+w ≤ s.limit.val) :
    (s.advance w).now.val = s.now.val+w := by
  simp only [advance,operand,set]
  omega

theorem advance_set (w t : ℕ) : (s.advance w).set t = s.set t := rfl

theorem descend_now (hs : s.now.val+1 ≤ s.limit.val) (w : ℕ) :
    (s.descend w).now.val = s.now.val+1 :=
  s.at_advance hs

theorem descend_limit (hs : s.now.val+1 ≤ s.limit.val) (w : ℕ) :
    (s.descend w).limit.val = s.now.val+1 + min w (s.limit.val-(s.now.val+1)) := by
  simp only [descend,push,s.at_advance hs]
  simp only [advance,set,operand]
  omega

/-- The return uses the child's current time, but reads the deadline
and tie bit from the top cell. No suspended starting time is needed. -/
theorem pop_descend (hs : s.now.val+1 ≤ s.limit.val) (w t : ℕ) :
    ((s.descend w).set t).pop =
      (s.set t,decide (w ≤ s.limit.val-(s.now.val+1))) := by
  rw [descend,pop_set,s.at_advance hs,advance_set]
  change (_,decide ((operand m w).val ≤ s.limit.val-(s.now.val+1))) = _
  simp only [operand]
  congr 2
  apply propext
  omega

end PathPrinting.Timer.Registers
