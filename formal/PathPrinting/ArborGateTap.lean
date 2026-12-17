module

public import PathPrinting.ArborGateRipple
public import PathPrinting.WireBranch

@[expose] public section
namespace PathPrinting.Physical.LocalBit

variable {b : ℕ}

def scanInput (e : Bool) (j : Fin (2 ^ b)) : Bits (Unit ⊕ Fin b) :=
  glue (single e) (binaryWord j)

/-- Every ripple instruction becomes one five-tap gate with a read-only enable. -/
def gatedRipple : Ripple.Gate b → Gate (Unit ⊕ Fin b) (Rail b)
  | .step i f =>
    { dst := .inl i.succ
      probe :=
        { tap := fun k =>
            if k = 0 then .input (.inl ())
            else if k = 1 then .input (.inr i)
            else if k = 2 then .work (.inl i.castSucc)
            else .low
          table := fun y => y 0 && f (y 1) (y 2) }
      safe := by
        intro k
        dsimp
        split
        · simp
        · split
          · simp
          · split
            · intro he
              have h := congrArg Fin.val (Sum.inl.inj (Source.work.inj he))
              simp at h
            · simp }
  | .copy =>
    Gate.binary (.inr ()) (.input (.inl ())) (.work (.inl (Fin.last b)))
      (· && ·) (by simp) (by simp)

theorem gatedRipple_act (g : Ripple.Gate b) (e : Bool) (j : Fin (2 ^ b))
    (z : Bits (Rail b)) :
    (gatedRipple g).act (scanInput e j) z =
      if e then (ripple g).act (binaryWord j) z else z := by
  cases g with
  | step i f =>
    rw [ripple, Gate.binary_act]
    change Function.update z (.inl i.succ)
        (z (.inl i.succ) ^^ (e && f (binaryWord j i) (z (.inl i.castSucc)))) =
      if e then Function.update z (.inl i.succ)
        (z (.inl i.succ) ^^ f (binaryWord j i) (z (.inl i.castSucc))) else z
    cases e <;> simp [Function.update_eq_self]
  | copy =>
    rw [gatedRipple, Gate.binary_act, ripple, Gate.unary_act]
    change Function.update z (.inr ()) (z (.inr ()) ^^ (e && z (.inl (Fin.last b)))) =
      if e then Function.update z (.inr ()) (z (.inr ()) ^^ z (.inl (Fin.last b))) else z
    cases e <;> simp [Function.update_eq_self]

end PathPrinting.Physical.LocalBit
