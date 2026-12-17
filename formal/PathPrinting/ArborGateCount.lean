module

public import PathPrinting.ArborGateMatch

@[expose] public section
namespace PathPrinting.Physical.LocalBit

variable {A J X : Type} {r l d : ℕ}

def Deck.fee : Deck J l → Reader.Counts
  | [] => 0
  | .inl _ :: t => fee t + (0,1)
  | .inr _ :: t => fee t + (1,0)

theorem Deck.fee_total (c : Deck J l) : (fee c).1 + (fee c).2 = List.length c := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    cases g <;> simp only [fee,Prod.fst_add,Prod.snd_add,List.length_cons] <;> omega

theorem Deck.fee_bits (c : List (Gate Unit J)) :
    fee (l := l) (bits c) = (0,c.length) := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    change fee (l := l) (bits c) + (0,1) = _
    rw [ih]
    rfl

variable [DecidableEq J] (e : Attached A X r l d ≃ Bits J)

theorem Deck.fee_calls (c : Deck J l) : (fee c).1 = (script e c).count := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    cases g with
    | inl g => exact ih
    | inr i => exact congrArg Nat.succ ih

theorem Deck.fee_run (c : Deck J l) (O : A → Word r) :
    fee c = (((script e c).run O).1,((script e c).run O).2.1) := by
  have h := (script e c).run_length O
  rw [length] at h
  have hc : (fee c).1 = ((script e c).run O).1 := by rw [Script.run_calls,fee_calls e c]
  refine Prod.ext hc ?_
  change (fee c).2 = ((script e c).run O).2.1
  have := fee_total c
  omega

theorem augmented {s : Script A X r l d} {c : Deck J l}
    (h : Implements s (Deck.script e c)) (O : A → Word r) (k : ℕ) :
    Reader.Within 5 ((((s.run O).1,(s.run O).2.1) : Reader.Counts) + (0,k))
      (Deck.fee c + (0,k)) := by
  rw [Deck.fee_run e c O]
  exact (h.run O).2.add ⟨rfl,show k ≤ 5*k by omega⟩

end PathPrinting.Physical.LocalBit
