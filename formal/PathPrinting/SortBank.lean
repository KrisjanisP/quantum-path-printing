module

public import PathPrinting.SortPause
public import PathPrinting.SortRoom

@[expose] public section
namespace PathPrinting.Electrical.Board.Slide
open Balls.Table

-- The index bank follows this order, with slot 7 spare.
namespace BankSlot
abbrev kSlot : Fin 8 := 0
abbrev xSlot : Fin 8 := 1
abbrev fuelSlot : Fin 8 := 2
abbrev holdSlot : Fin 8 := 3
abbrev rowCountSlot : Fin 8 := 4
abbrev countdownQuotSlot : Fin 8 := 5
abbrev countdownRemSlot : Fin 8 := 6

abbrev comparisonsSlot : Fin 4 := 0
abbrev visitsSlot : Fin 4 := 1
abbrev activeSlot : Fin 8 := 0
end BankSlot
open BankSlot

/-- Save both buffers, the insertion registers and the padded-loop countdown. -/
def dump {n : ℕ} (p : Pause n) : File n :=
  let (k,(front,comparisons,visits),hand) := p.1
  let t := p.2.2
  have hquot : t.val / (n+1) < n+1 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).2
    rw [show (n+1)*(n+1) = steps n+1 by unfold steps; ring]
    exact t.isLt
  (front.get,p.2.1.get,
    ![some k,hand.map Prod.fst,hand.map (·.2.1),hand.bind (·.2.2.1),
      hand.map (·.2.2.2),some ⟨t.val / (n+1),hquot⟩,
      some ⟨t.val % (n+1),Nat.mod_lt _ (Nat.succ_pos n)⟩,none],
    ![comparisons,visits,0,0],
    ![hand.isSome,false,false,false,false,false,false,false])

/-- Read the saved registers; unused fields can be arbitrary. -/
def restore {n : ℕ} (f : File n) : Pause n :=
  let (front,back,idx,tally,flags) := f
  let readIndex := fun i => (idx i).getD 0
  let hand : Option (Hand n) :=
    if flags activeSlot then
      some (readIndex xSlot,readIndex fuelSlot,idx holdSlot,readIndex rowCountSlot)
    else none
  ((readIndex kSlot,(Vector.ofFn front,tally comparisonsSlot,tally visitsSlot),hand),
    Vector.ofFn back,
    capNat (steps n) ((n+1)*(readIndex countdownQuotSlot).val +
      (readIndex countdownRemSlot).val))

private theorem ofFn_get {n : ℕ} (v : Buffer n) : Vector.ofFn v.get = v := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  rfl

theorem restore_dump {n : ℕ} (p : Pause n) : restore (dump p) = p := by
  rcases p with ⟨⟨k,⟨front,comparisons,visits⟩,hand⟩,back,t⟩
  have ht : capNat (steps n) ((n+1)*(t.val / (n+1)) + t.val % (n+1)) = t := by
    apply Fin.ext
    change min ((n+1)*(t.val / (n+1)) + t.val % (n+1)) (steps n) = t.val
    rw [Nat.div_add_mod,min_eq_left (Nat.le_of_lt_succ t.isLt)]
  change ((k,(Vector.ofFn front.get,comparisons,visits),_),Vector.ofFn back.get,
    capNat (steps n) ((n+1)*(t.val / (n+1)) + t.val % (n+1))) = _
  rw [ofFn_get,ofFn_get,ht]
  cases hand <;> rfl

theorem dump_injective {n : ℕ} : Function.Injective (dump (n := n)) :=
  Function.LeftInverse.injective restore_dump

end PathPrinting.Electrical.Board.Slide
