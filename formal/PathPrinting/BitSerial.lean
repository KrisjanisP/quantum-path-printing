module

public import PathPrinting.BitStep
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace PathPrinting.Bits

variable {d w : ℕ}

abbrev Duo (d w : ℕ) := Bool → Buffer d w

structure Write (d w : ℕ) where
  src : Bool
  dst : Pos d w
  c : Cell d w

def Write.eval (i : Write d w) (m : Duo d w) : Duo d w :=
  fun b p => if b = !i.src ∧ p = i.dst then i.c.eval (m i.src) else m b p

abbrev Code (d w : ℕ) := List (Write d w)

def Code.run (p : Code d w) (m : Duo d w) : Duo d w :=
  p.foldl (fun x i => i.eval x) m

private def writes (l : Line d w) (b : Bool) (xs : List (Pos d w)) : Code d w :=
  xs.map (fun x => ⟨b, x, l x⟩)

private theorem writes_dest (l : Line d w) (b : Bool) (xs : List (Pos d w))
    (m : Duo d w) (p : Pos d w) :
    Code.run (writes l b xs) m (!b) p =
      if p ∈ xs then (l p).eval (m b) else m (!b) p := by
  classical
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    change Code.run (writes l b xs) (Write.eval ⟨b,x,l x⟩ m) (!b) p = _
    rw [ih]
    have hs : Write.eval ⟨b,x,l x⟩ m b = m b := by
      funext y
      cases b <;> simp [Write.eval]
    rw [hs]
    by_cases h : p ∈ xs
    · simp [h]
    · by_cases e : p = x
      · subst p
        simp [h, Write.eval]
      · simp [h, e, Write.eval]

private def positions (d w : ℕ) : List (Pos d w) :=
  (List.finRange d).product (List.finRange w)

private theorem positions_length : (positions d w).length = d * w :=
  (List.length_product _ _).trans (by simp)

/-- Visit every bit in word-major order. The order is independent of
the cell functions, so the same loader works for every immediate. -/
def Line.issue (l : Line d w) (b : Bool) : Code d w :=
  ((List.finRange d).product (List.finRange w)).map fun p => ⟨b,p,l p⟩

private theorem issue_eq (l : Line d w) (b : Bool) :
    l.issue b = writes l b (positions d w) := rfl

theorem Line.issue_length (l : Line d w) (b : Bool) : (l.issue b).length = d*w := by
  simp [issue_eq,writes,positions_length]

theorem Line.issue_run (l : Line d w) (b : Bool) (m : Duo d w) :
    Code.run (l.issue b) m (!b) = l.eval (m b) := by
  funext p
  have hp : p ∈ positions d w := List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩
  rw [issue_eq,writes_dest,ite_eq_left hp]
  rfl

theorem Line.serial (l : Line d w) (b : Bool) :
    ∃ q : Code d w, q.length = d*w ∧ ∀ m, q.run m (!b) = l.eval (m b) :=
  ⟨l.issue b,l.issue_length b,l.issue_run b⟩

theorem Program.serial (p : Program d w) (b : Bool) :
    ∃ (q : Code d w) (out : Bool), q.length = p.length * (d*w) ∧
      ∀ m : Duo d w, Code.run q m out = Program.run p (m b) := by
  induction p generalizing b with
  | nil => exact ⟨[], b, by simp, fun _ => rfl⟩
  | cons l p ih =>
    obtain ⟨q, out, hlen, hq⟩ := ih (!b)
    refine ⟨l.issue b ++ q, out, ?_, ?_⟩
    · simp [Line.issue_length, hlen, Nat.add_mul, Nat.add_comm]
    · intro m
      rw [Code.run, List.foldl_append]
      change Code.run q (Code.run (l.issue b) m) out = _
      rw [hq, Line.issue_run]
      rfl

theorem duo_card (d w : ℕ) : Fintype.card (Duo d w) = 2^(2*(d*w)) := by
  classical
  simp [Duo, Buffer, Pos, Fintype.card_prod, ← Nat.pow_mul, Nat.mul_comm]

end PathPrinting.Bits
