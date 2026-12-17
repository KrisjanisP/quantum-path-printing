module

public import PathPrinting.SortPause

@[expose] public section
namespace PathPrinting.Electrical.Board.Slide
open Balls.Table
variable {E : Type} {n : ℕ} (ω : ℕ → Option E) (cmp : ℕ → ℕ → Bool)

def settle (r : Register n) (p : Buffer n × Fin (n+1) × Fin (n+1)) : Register n :=
  (p.1,capNat (n*n) (r.2.1.val+p.2.1.val),capNat (n*n) (r.2.2.val+p.2.2.val))

/-- One cell visit, including the comparison if still searching.
The exhausted branch also defines the transition on malformed tables. -/
def move (left : Fin (n+1)) (r : Register n) (x : Fin (n+1))
    (hold : Cell n) (c : Fin (n+1)) : Fin (n+1) → Cursor n
  | ⟨0,_⟩ => (left,settle r (r.1,c,Fin.last n),none)
  | ⟨k+1,h⟩ =>
    let i := n-(k+1)
    have hi : i < n := by omega
    let shift := fun a y c' =>
      (left,(r.1.set i (some a),r.2),some (x,⟨k,by omega⟩,some y,c'))
    match r.1[i] with
    | none => (left,settle r (r.1.set i (some (hold.getD x)),c,⟨i+1,by omega⟩),none)
    | some y =>
      match hold with
      | some a => shift a y c
      | none =>
        let next := capNat n (c.val+1)
        if cmp x.val y.val then shift x y next
        else (left,r,some (x,⟨k,by omega⟩,none,next))

/-- Each tick either tests a single input for liveness, visits one buffer
cell, settles an exhausted sweep or idles. The input is external. -/
def tick : Cursor n → Cursor n
  | (left,r,some (x,fuel,hold,c)) => move cmp left r x hold c fuel
  | (⟨0,_⟩,r,none) => (0,r,none)
  | (⟨k+1,h⟩,r,none) =>
    let left : Fin (n+1) := ⟨k,by omega⟩
    if (ω k).isSome then (left,r,some (left,Fin.last n,none,0))
    else (left,r,none)

def remainingTicks (s : Cursor n) : ℕ :=
  s.1.val*(n+2) + match s.2.2 with
    | none => 0
    | some a => a.2.1.val + 1

/-- A proof observation: finish the pending row, then the remaining input. -/
def value (s : Cursor n) : Register n :=
  let r := s.2.1
  let t := match s.2.2 with
    | none => r
    | some (x,fuel,hold,c) =>
      settle r (sweep cmp x fuel.val (Nat.le_of_lt_succ fuel.isLt) r.1 hold c)
  loop ω cmp s.1.val (Nat.le_of_lt_succ s.1.isLt) t

theorem tick_value (s : Cursor n) : value ω cmp (tick ω cmp s) = value ω cmp s := by
  rcases s with ⟨left,r,_|⟨x,⟨_|j,hj⟩,hold,c⟩⟩
  · rcases left with ⟨_|k,h⟩
    · rfl
    · simp only [tick]
      split <;> simp_all [value,loop,load,insert,settle]
  · rfl
  · simp only [tick,move]
    split <;> try split <;> try split
    all_goals simp_all [value,sweep,settle]

theorem tick_lt (s : Cursor n) (h : 0 < remainingTicks s) :
    remainingTicks (tick ω cmp s) < remainingTicks s := by
  rcases s with ⟨left,r,_|⟨x,⟨_|j,hj⟩,hold,c⟩⟩
  · rcases left with ⟨_|k,hk⟩
    · simp [remainingTicks] at h
    · simp only [tick]
      split <;> simp only [remainingTicks,Nat.succ_mul,Fin.val_last] <;> omega
  · simp [tick,move,remainingTicks]
  · simp only [tick,move]
    split <;> try split <;> try split
    all_goals simp only [remainingTicks]; omega

end PathPrinting.Electrical.Board.Slide
