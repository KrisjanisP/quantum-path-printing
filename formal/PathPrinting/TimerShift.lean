module

public import PathPrinting.TimerLayout

@[expose] public section
namespace PathPrinting.Timer.Chip
open Bits

variable {d w : ℕ}

def staged (op : Op) (s : File d w) : File d w :=
  if op = .pop then s else {s with bit := s.fits, room := s.limit-s.now}

def Ready (op : Op) (s : File d w) (a : Buffer (slots d) w) :=
  (∀ j, j < temp d → chunk a j = chunk (pattern (staged op s)) j) ∧
    (op ≠ .pop → chunk a (temp d) = s.reach)

def zeroCell : Bits.Cell d w := ⟨.const false,.const false,.const false,fun a _ _ => a⟩

/-- Two copies of the same shift, one for limits and one for ownership.
All address choices in this line are fixed by the operation and indices. -/
def shift (op : Op) (d base src j i : ℕ) : Bits.Cell (slots d) w :=
  match op with
  | .spend => takeBit j i
  | .push => takeBit (if j = base then src else j-1) i
  | .pop => if j+1 < base+(d+1) then takeBit (j+1) i else zeroCell

def select (d i : ℕ) : Bits.Cell (slots d) w :=
  ⟨atBit 1 0,atBit (temp d) i,atBit 4 i,fun u x y => if u then x else y⟩

def route (d : ℕ) (op : Op) (j i : ℕ) : Bits.Cell (slots d) w :=
  if j < 5 then
    match op with
    | .spend => if j = 3 then select d i else takeBit j i
    | .push => if j = 4 then select d i else takeBit j i
    | .pop => takeBit (if j = 1 then ties d else if j = 4 then 5 else j) i
  else if j < ties d then shift op d 5 4 j i
  else if j < temp d then shift op d (ties d) 1 j i
  else zeroCell

def finish (d w : ℕ) (op : Op) : Line (slots d) w :=
  fun p => route d op p.1.val p.2.val

private theorem mux {op : Op} {s : File d w} {a : Buffer (slots d) w}
    (h : Ready op s a) (hp : op ≠ .pop) (i : Fin w) :
    (select d i.val).eval a = s.stop.getLsbD i.val := by
  have hl := (h.1 4 (by unfold temp ties; omega)).trans (header _).2.2.2.2
  have hb := (h.1 1 (by unfold temp ties; omega)).trans (header _).2.1
  simp only [select,Bits.Cell.eval,tap_at,h.2 hp,hl,hb,staged,hp,ite_false,
    oneBit_zero (Nat.zero_lt_of_lt i.isLt),File.stop]
  split <;> rfl

private theorem low {op : Op} {s : File d w} {a : Buffer (slots d) w}
    (h : Ready op s a) :
    let b := (finish d w op).eval a
    let z := step op s
    chunk b 0 = z.arg ∧ chunk b 1 = oneBit w z.bit ∧ chunk b 2 = z.room ∧
    chunk b 3 = z.now ∧ chunk b 4 = z.limit := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := header (staged op s)
  have he (j) (hj : j ≤ 4) := h.1 j (by unfold temp ties; omega)
  have hv := (h.1 (5+((0 : Fin (d+1)).val)) (by simp [temp,ties]; omega)).trans (saved_word _ 0)
  have ht := (h.1 (ties d+((0 : Fin (d+1)).val)) (by simp [temp])).trans (saved_tie _ 0)
  simp only [Fin.val_zero,Nat.add_zero] at hv ht
  have hf0 := (he 0 (by decide)).trans h0
  have hf1 := (he 1 (by decide)).trans h1
  have hf2 := (he 2 (by decide)).trans h2
  have hf3 := (he 3 (by decide)).trans h3
  have hf4 := (he 4 (by decide)).trans h4
  dsimp only
  cases op <;> refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    apply chunk_line _ _ (by unfold slots; omega)
    intro i
    simp +decide only [finish,route,ite_true,ite_false]
    first
    | exact mux h (by decide) i
    | rw [takeBit_eval]
      first | rw [hv] | rw [ht] | rw [hf0] | rw [hf1] | rw [hf2] | rw [hf3] | rw [hf4]
      rfl

private theorem stack_bit {op : Op} {s : File d w} {a : Buffer (slots d) w}
    (h : Ready op s a) (j : Fin (d+1)) (i : Fin w) :
    ((shift op d 5 4 (5+j.val) i.val).eval a = ((step op s).saved j).1.getLsbD i.val) ∧
    ((shift op d (ties d) 1 (ties d+j.val) i.val).eval a =
      (oneBit w ((step op s).saved j).2).getLsbD i.val) := by
  have hd (k : Fin (d+1)) := (h.1 (5+k.val) (by unfold temp ties; omega)).trans
    (saved_word _ k)
  have ht (k : Fin (d+1)) := (h.1 (ties d+k.val) (by unfold temp; omega)).trans
    (saved_tie _ k)
  have hx := (h.1 4 (by unfold temp ties; omega)).trans (header _).2.2.2.2
  have hy := (h.1 1 (by unfold temp ties; omega)).trans (header _).2.1
  cases op with
  | spend =>
    simp only [shift,takeBit_eval,hd j,ht j]
    exact ⟨rfl,rfl⟩
  | push =>
    by_cases hj : j.val = 0
    · simp only [shift,hj,Nat.add_zero,ite_true,takeBit_eval,hx,hy,step,File.down]
      exact ⟨rfl,rfl⟩
    · let k : Fin (d+1) := ⟨j.val-1,by omega⟩
      simp only [shift,show 5+j.val ≠ 5 by omega,show ties d+j.val ≠ ties d by omega,
        ite_false,show 5+j.val-1 = 5+k.val by dsimp [k]; omega,
        show ties d+j.val-1 = ties d+k.val by dsimp [k]; omega,takeBit_eval,hd k,ht k,
        step,File.down,hj]
      exact ⟨rfl,rfl⟩
  | pop =>
    by_cases hj : j.val+1 < d+1
    · let k : Fin (d+1) := ⟨j.val+1,hj⟩
      simp only [shift,Nat.add_assoc,Nat.add_lt_add_iff_left,hj,ite_true,takeBit_eval,
        step,File.up,dite_true]
      rw [hd k,ht k]
      exact ⟨rfl,rfl⟩
    · simp [shift,show ¬ 5+j.val+1 < 5+(d+1) by omega,
        show ¬ ties d+j.val+1 < ties d+(d+1) by omega,step,File.up,hj,zeroCell,
        Bits.Cell.eval,Tap.eval,oneBit]

theorem finish_run {op : Op} {s : File d w} {a : Buffer (slots d) w}
    (h : Ready op s a) : (finish d w op).eval a = pattern (step op s) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := low h
  apply pattern_ext _ _ h0 h1 h2 h3 h4
  · intro j
    apply chunk_line _ _ (by unfold slots; omega)
    intro i
    simp only [finish,route,show ¬ 5+j.val < 5 by omega,
      show 5+j.val < ties d by unfold ties; omega,ite_false,ite_true]
    exact (stack_bit h j i).1
  · intro j
    apply chunk_line _ _ (by unfold slots ties; omega)
    intro i
    simp only [finish,route,show ¬ ties d+j.val < 5 by unfold ties; omega,
      show ¬ ties d+j.val < ties d by omega,show ties d+j.val < temp d by unfold temp; omega,
      ite_false,ite_true]
    exact (stack_bit h j i).2
  · intro j hj hl
    apply chunk_line _ _ hl
    intro i
    have ht : ties d ≤ j := by unfold temp at hj; omega
    have hu : 5 ≤ j := by unfold ties at ht; omega
    simp [finish,route,Nat.not_lt.mpr hj,Nat.not_lt.mpr ht,Nat.not_lt.mpr hu,
      zeroCell,Bits.Cell.eval,Tap.eval]

end PathPrinting.Timer.Chip
