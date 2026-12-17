module

public import PathPrinting.BraidCut

@[expose] public section
namespace PathPrinting.Hidden.Braid
open Kind Seam
variable {m : ℕ}

/-- Track a vertex of the old list to a position of the new list.
The last piece of the connector and first of the east arm reverse. -/
def move (e : ℕ) (d : Draw m) (t : Kind) (u : ℕ) : Kind × ℕ :=
  let a := cut e d t one
  let b := cut e d t two
  let c := cut e d t three
  match t with
  | beam =>
    if u < a then (west,u) else
    if u < b then (east,cut e d.swap east two + (u-a)) else
    if u < c then (west,cut e d.swap west two + (u-b)) else (east,size m e-1-u)
  | west =>
    if u < a then (beam,u) else
    if u < b then (east,cut e d.swap east one + (u-a)) else
    if u < c then (beam,cut e d.swap beam two + (u-b)) else (west,u)
  | east =>
    if u < a then (beam,size m e-1-u) else
    if u < b then (west,cut e d.swap west one + (u-a)) else
    if u < c then (beam,cut e d.swap beam one + (u-b)) else (east,u)

theorem move_lt (e : ℕ) (d : Draw m) (t : Kind) {u : ℕ} (hu : u < size m e) :
    (move e d t u).2 < size m e := by
  cases t <;> simp only [move] <;> split_ifs <;> simp only [cut,size,Prod.swap] at * <;> omega

theorem move_back (e : ℕ) (d : Draw m) (t : Kind) {u : ℕ} (hu : u < size m e) :
    move e d.swap (move e d t u).1 (move e d t u).2 = (t,u) := by
  cases t <;> simp only [move] <;> split_ifs
  all_goals simp only [cut,size,Prod.swap,Prod.mk.injEq,eq_self,reduceCtorEq,true_and,false_and] at *
  all_goals omega

/-- The two vertices surrounding a cut become the inverse splice. -/
theorem move_seam (e : ℕ) (d : Draw m) (t : Kind) (s : Seam) :
    (move e d t (cut e d t s - 1),move e d t (cut e d t s)) = splice e d.swap t s := by
  cases t <;> cases s <;> simp only [move,splice] <;> split_ifs
  all_goals simp only [cut,size,Prod.swap,Prod.mk.injEq,eq_self,reduceCtorEq,true_and,false_and,and_false] at *
  all_goals omega

theorem move_interior (e : ℕ) (d : Draw m) (t : Kind) {u : ℕ} (hu : u+1 < size m e)
    (hs : ∀ s, u+1 ≠ cut e d t s) :
    (move e d t u).1 = (move e d t (u+1)).1 ∧
      ((move e d t u).2 + 1 = (move e d t (u+1)).2 ∨
       (move e d t (u+1)).2 + 1 = (move e d t u).2) := by
  have h₁ := hs one
  have h₂ := hs two
  have h₃ := hs three
  cases t <;> simp only [move] <;> split_ifs <;>
    simp only [cut,size,eq_self,true_and,false_and,true_or] at * <;> omega

theorem move_ends (e : ℕ) (d : Draw m) :
    move e d beam 0 = (west,0) ∧ move e d west 0 = (beam,0) ∧
    move e d beam (size m e-1) = (east,0) ∧ move e d east 0 = (beam,size m e-1) := by
  simp only [move]
  split_ifs <;> simp only [cut,size,Prod.swap,Prod.mk.injEq,eq_self,reduceCtorEq,true_and,and_true,
    false_and,and_false] at * <;> omega

end PathPrinting.Hidden.Braid
