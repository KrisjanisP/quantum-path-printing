module

public import PathPrinting.HashNumeral
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

namespace PathPrinting.Hash

open scoped BigOperators

inductive Tap (r : ℕ) where
  | translate (i : Fin r)
  | product (i j : Fin r)

def gates (r : ℕ) : List (Tap r) :=
  (List.finRange r).flatMap fun i =>
    Tap.translate i :: (List.finRange r).map (Tap.product i)

def contribution {r : ℕ} (t : Tap r) (s : Seed r) (x : Bits r) : Bits r :=
  match t with
  | .translate i => fun k => if k = i then s.2 i else 0
  | .product i j => fun k => if k = i then s.1 ⟨i.val + (r-1-j.val), by omega⟩ * x j else 0

def run {r : ℕ} (p : List (Tap r)) (s : Seed r) (x y : Bits r) : Bits r :=
  p.foldl (fun z t => z + contribution t s x) y

theorem gates_length (r : ℕ) : (gates r).length = r*(r+1) := by
  simp [gates, List.length_flatMap]

private theorem run_eq {r : ℕ} (p : List (Tap r)) (s : Seed r) (x y : Bits r) :
    run p s x y = y + (p.map fun t => contribution t s x).sum := by
  induction p generalizing y with
  | nil => simp [run]
  | cons t p ih =>
    change run p s x (y + contribution t s x) = _
    rw [ih]
    simp [add_assoc]

theorem run_gates {r : ℕ} (s : Seed r) (x y : Bits r) :
    run (gates r) s x y = y + hash s x := by
  rw [run_eq]
  congr 1
  funext k
  rw [gates, List.map_flatMap]
  simp only [List.flatMap, List.sum_flatten, List.map_map, List.map_cons]
  simp only [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  simp [contribution, hash, toeplitz, Finset.sum_apply, ← List.sum_toFinset _ (List.nodup_finRange _), Finset.sum_add_distrib, eq_comm]

theorem run_reverse {r : ℕ} (p : List (Tap r)) (s : Seed r) (x y : Bits r) :
    run p.reverse s x (run p s x y) = y := by
  rw [run_eq, run_eq]
  simp only [List.map_reverse, List.sum_reverse]
  funext i
  simp only [Pi.add_apply]
  have h : (p.map fun t => contribution t s x).sum i +
      (p.map fun t => contribution t s x).sum i = 0 := by
    generalize (p.map fun t => contribution t s x).sum i = z
    fin_cases z <;> decide
  rw [add_assoc, h, add_zero]

end PathPrinting.Hash
