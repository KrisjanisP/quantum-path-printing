module

public import PathPrinting.TableCost
public import PathPrinting.TableArgmin
public import PathPrinting.NeighborGrid

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Table

variable {V : Type} [LinearOrder V]

def scored (X Z Y : Finset V) (l r : Grid V) : Grid V × ℕ :=
  if Z.Nonempty then
    fill (fun p =>
      let a := minimize (candidate l r p.1 p.2) (Z.sort (· ≤ ·))
      ( (p, match a.1 with
          | some (z,c) => (c,.inr z)
          | none => (0,.inl [])), a.2)) (pairKeys X Y)
  else ([],0)

def mergeRate (A : ℕ) := A*A*(A*(A*A+A*A+1+1)+1)

theorem scored_eq (X Z Y : Finset V) (l r : Grid V) :
    (scored X Z Y l r).1 = merge X Z Y l r := by
  by_cases hz : Z.Nonempty
  · have hb (p : V × V) :
        (minimize (candidate l r p.1 p.2) (Z.sort (· ≤ ·))).2 ≤
          Z.card * (l.length + r.length + 1 + 1) := by
      simpa using minimize_bound (candidate l r p.1 p.2) (Z.sort (· ≤ ·))
        (fun z => candidate_work l r p.1 p.2 z)
    simp only [scored, merge, dite_eq_left hz, ite_eq_left hz]
    rw [(fill_eq (fun p : V × V =>
      let a := minimize (candidate l r p.1 p.2) (Z.sort (· ≤ ·))
      ((p, (match a.1 with
        | some (z,c) => (c,.inr z)
        | none => (0,.inl []) : Cell V)), a.2)) _ hb).1]
    simp only [pairKeys, List.map_flatMap, List.map_map, tabulate]
    congr 1
    funext x
    congr 1
    funext y
    simp only [Function.comp_apply, minimize_best Z hz, candidate_eq, joinCell]
  · simp [scored, merge, hz]

theorem scored_bound {A : ℕ} {X Z Y : Finset V} {l r : Grid V}
    (hx : X.card ≤ A) (hz : Z.card ≤ A) (hy : Y.card ≤ A)
    (hl : l.length ≤ A*A) (hr : r.length ≤ A*A) :
    (scored X Z Y l r).2 ≤ mergeRate A := by
  by_cases h : Z.Nonempty
  · have hb (p : V × V) :
        (minimize (candidate l r p.1 p.2) (Z.sort (· ≤ ·))).2 ≤
          A * (A*A + A*A + 1 + 1) := by
      have hm := minimize_bound (candidate l r p.1 p.2) (Z.sort (· ≤ ·))
        (fun z => candidate_work l r p.1 p.2 z)
      simp only [Finset.length_sort] at hm
      exact hm.trans (Nat.mul_le_mul hz (by omega))
    simp only [scored, ite_eq_left h]
    have hf := (fill_eq (fun p : V × V =>
      let a := minimize (candidate l r p.1 p.2) (Z.sort (· ≤ ·))
      ((p, (match a.1 with
        | some (z,c) => (c,.inr z)
        | none => (0,.inl []) : Cell V)), a.2)) (pairKeys X Y) hb).2
    rw [pairKeys_length] at hf
    exact hf.trans (Nat.mul_le_mul (Nat.mul_le_mul hx hy) (le_refl _))
  · simp [scored, h]

end PathPrinting.Balls.Table
