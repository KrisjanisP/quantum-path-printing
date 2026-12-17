module

public import PathPrinting.TableShape

@[expose] public section
namespace PathPrinting.Balls.Table

variable {V : Type} [LinearOrder V]

/-- First match, including the default on a missing pair. The second
field counts inspected keys, whether or not a match is found. -/
def lookup (x y : V) : Grid V → Cell V × ℕ
  | [] => ((0,.inl []),0)
  | ((a,b),c) :: es =>
      if a = x ∧ b = y then (c,1)
      else let q := lookup x y es; (q.1,q.2+1)

theorem lookup_eq (x y : V) (g : Grid V) :
    (lookup x y g).1 = getCell g x y ∧ (lookup x y g).2 ≤ g.length := by
  induction g with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons e l ih =>
    rcases e with ⟨⟨a,b⟩,q⟩
    rw [lookup,getCell]
    split
    · simp
    · exact ⟨ih.1,Nat.succ_le_succ ih.2⟩

def candidate (l r : Grid V) (x y z : V) : ℕ × ℕ :=
  let a := lookup x z l
  let b := lookup z y r
  (a.1.1 + b.1.1, a.2 + b.2 + 1)

theorem candidate_eq (l r : Grid V) (x y z : V) :
    (candidate l r x y z).1 = (getCell l x z).1 + (getCell r z y).1 := by
  simp only [candidate,(lookup_eq x z l).1,(lookup_eq z y r).1]

theorem candidate_work (l r : Grid V) (x y z : V) :
    (candidate l r x y z).2 ≤ l.length + r.length + 1 :=
  Nat.succ_le_succ (Nat.add_le_add (lookup_eq x z l).2 (lookup_eq z y r).2)

/-- This holds even for candidates that lose the comparison. -/
theorem candidate_fits {l r : Grid V} {A R n : ℕ}
    (hl : Small A R n l) (hr : Small A R n r) (x y z : V) :
    (candidate l r x y z).1 ≤ R*2^(n+1) := by
  rw [candidate_eq,pow_succ,← Nat.mul_assoc,Nat.mul_two]
  exact Nat.add_le_add (hl.read x z) (hr.read z y)

/-- Traverse the input list, charging one record store in addition to
the cell computation. -/
def fill {X Y : Type} (f : X → Y × ℕ) : List X → List Y × ℕ
  | [] => ([],0)
  | x :: xs =>
      let a := f x
      let b := fill f xs
      (a.1 :: b.1, b.2 + (a.2+1))

theorem fill_eq {X Y : Type} (f : X → Y × ℕ) (xs : List X) {c : ℕ}
    (hf : ∀ x, (f x).2 ≤ c) :
    (fill f xs).1 = xs.map (fun x => (f x).1) ∧ (fill f xs).2 ≤ xs.length * (c+1) := by
  induction xs with
  | nil => simp [fill]
  | cons x xs ih =>
    rw [fill,List.map_cons,List.length_cons,Nat.succ_mul]
    exact ⟨congrArg (List.cons _) ih.1,Nat.add_le_add ih.2 (Nat.succ_le_succ (hf x))⟩

end PathPrinting.Balls.Table
