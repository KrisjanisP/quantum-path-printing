module

public import Mathlib.Data.List.Sort
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace PathPrinting.Electrical.Board

/-- Insert an item, counting each comparison with a visited head. -/
def place (cmp : ℕ → ℕ → Bool) (x : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([x], 0)
  | y :: ys =>
    if cmp x y then (x :: y :: ys, 1)
    else
      let p := place cmp x ys
      (y :: p.1, p.2 + 1)

/-- Right-recursive insertion sort, with its comparison count. -/
def sort (cmp : ℕ → ℕ → Bool) : List ℕ → List ℕ × ℕ
  | [] => ([], 0)
  | x :: xs =>
    let s := sort cmp xs
    let p := place cmp x s.1
    (p.1, s.2 + p.2)

theorem place_eq_orderedInsert (cmp : ℕ → ℕ → Bool) (x : ℕ) (l : List ℕ) :
    (place cmp x l).1 = List.orderedInsert (fun i j => cmp i j = true) x l := by
  induction l with
  | nil => simp [place]
  | cons y ys ih =>
    cases h : cmp x y <;> simp [place, List.orderedInsert_cons, h, ih]

theorem sort_eq_insertionSort (cmp : ℕ → ℕ → Bool) (l : List ℕ) :
    (sort cmp l).1 = List.insertionSort (fun i j => cmp i j = true) l := by
  induction l with
  | nil => simp [sort]
  | cons x xs ih =>
    simp only [sort, List.insertionSort_cons, place_eq_orderedInsert, ih]

theorem sort_perm (cmp : ℕ → ℕ → Bool) (l : List ℕ) :
    (sort cmp l).1.Perm l := by
  rw [sort_eq_insertionSort]
  exact List.perm_insertionSort _ l

theorem sort_ordered (cmp : ℕ → ℕ → Bool)
    (ht : ∀ i j, cmp i j = true ∨ cmp j i = true)
    (hs : ∀ i j k, cmp i j = true → cmp j k = true → cmp i k = true)
    (l : List ℕ) : (sort cmp l).1.Pairwise (fun i j => cmp i j = true) := by
  let : Std.Total (fun i j => cmp i j = true) := ⟨ht⟩
  let : IsTrans ℕ (fun i j => cmp i j = true) := ⟨hs⟩
  rw [sort_eq_insertionSort]
  exact List.pairwise_insertionSort _ l

theorem place_cost (cmp : ℕ → ℕ → Bool) (x : ℕ) (l : List ℕ) :
    (place cmp x l).2 ≤ l.length := by
  induction l with
  | nil => simp [place]
  | cons y ys ih =>
    cases h : cmp x y <;> simp [place, h]
    omega

theorem sort_cost (cmp : ℕ → ℕ → Bool) (l : List ℕ) :
    2 * (sort cmp l).2 ≤ l.length * (l.length - 1) := by
  induction l with
  | nil => simp [sort]
  | cons x xs ih =>
    have hp := place_cost cmp x (sort cmp xs).1
    have hl := (sort_perm cmp xs).length_eq
    rw [hl] at hp
    change 2 * ((sort cmp xs).2 + (place cmp x (sort cmp xs).1).2) ≤
      (xs.length + 1) * ((xs.length + 1) - 1)
    cases xs with
    | nil => simp [sort, place]
    | cons z zs =>
      simp only [List.length_cons, Nat.succ_sub_one, Nat.succ_mul] at ih hp ⊢
      simp only [Nat.mul_succ]
      omega

end PathPrinting.Electrical.Board
