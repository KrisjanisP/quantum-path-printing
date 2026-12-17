module

public import PathPrinting.BitAssembly

@[expose] public section
namespace PathPrinting.Bits

variable {d w : ℕ}

/-- The source bank after `i` complete lines. -/
def parity (src : Bool) (i : ℕ) : Bool :=
  src ^^ decide (i % 2 = 1)

private theorem parity_zero (src : Bool) : parity src 0 = src := by
  simp [parity]

private theorem parity_succ (src : Bool) (i : ℕ) :
    parity src (i + 1) = parity (!src) i := by
  by_cases h : i % 2 = 1
  · have hs : (i + 1) % 2 ≠ 1 := by omega
    cases src <;> simp [parity, h, hs]
  · have hs : (i + 1) % 2 = 1 := by omega
    cases src <;> simp [parity, h, hs]

theorem Program.assemble_out (p : Program d w) (src : Bool) :
    p.assemble.out src = parity src p.length := by
  induction p generalizing src with
  | nil => exact (parity_zero src).symm
  | cons l p ih =>
    change (Program.assemble p).out (!src) = parity src (p.length + 1)
    rw [parity_succ, ih]

private theorem get_product {α β : Type*} (xs : List α) (ys : List β)
    {i j : ℕ} {x : α} {y : β} (hi : xs[i]? = some x) (hj : ys[j]? = some y) :
    (xs.product ys)[i * ys.length + j]? = some (x, y) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    change ((ys.map fun b => (a, b)) ++ xs.product ys)[i * ys.length + j]? = _
    cases i with
    | zero =>
      change some a = some x at hi
      obtain rfl := Option.some.inj hi
      have hj' : j < (ys.map fun b => (a, b)).length := by
        rw [List.length_map]
        exact (List.getElem?_eq_some_iff.mp hj).choose
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left hj',
        List.getElem?_map, hj, Option.map_some]
    | succ i =>
      have hle : (ys.map fun b => (a, b)).length ≤ (i + 1) * ys.length + j := by
        simp only [List.length_map, Nat.succ_mul]
        omega
      have hsub : (i + 1) * ys.length + j - ys.length = i * ys.length + j := by
        rw [Nat.succ_mul]
        omega
      rw [List.getElem?_append_right hle, List.length_map, hsub]
      exact ih hi

private theorem finRange_get {n : ℕ} (j : Fin n) : (List.finRange n)[j.val]? = some j := by
  have hj : j.val < (List.finRange n).length := by simp
  rw [List.getElem?_eq_getElem hj, List.getElem_finRange]
  exact congrArg some (Fin.ext rfl)

theorem Line.issue_get (g : Line d w) (src : Bool) (j : Fin d) (k : Fin w) :
    (g.issue src)[j.val * w + k.val]? = some ⟨src, (j, k), g (j, k)⟩ := by
  have h := get_product (List.finRange d) (List.finRange w) (finRange_get j) (finRange_get k)
  rw [List.length_finRange] at h
  simp only [Line.issue, List.getElem?_map, h, Option.map_some]

theorem Program.assemble_get (p : Program d w) (src : Bool) (i : ℕ) (g : Line d w)
    (hi : p[i]? = some g) (j : Fin d) (k : Fin w) :
    (p.assemble.code src)[i * (d * w) + (j.val * w + k.val)]? =
      some ⟨parity src i, (j, k), g (j, k)⟩ := by
  induction p generalizing src i with
  | nil => simp at hi
  | cons l p ih =>
    change (l.issue src ++ (Program.assemble p).code (!src))[i * (d * w) +
      (j.val * w + k.val)]? = _
    cases i with
    | zero =>
      change some l = some g at hi
      obtain rfl := Option.some.inj hi
      have hjk : j.val * w + k.val < (l.issue src).length := by
        rw [Line.issue_length]
        have hmul := Nat.mul_le_mul_right w (Nat.succ_le_of_lt j.isLt)
        rw [Nat.succ_mul] at hmul
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) hmul
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left hjk, parity_zero]
      exact l.issue_get src j k
    | succ i =>
      have hle : (l.issue src).length ≤ (i + 1) * (d * w) + (j.val * w + k.val) := by
        rw [Line.issue_length, Nat.succ_mul]
        omega
      have hsub :
          (i + 1) * (d * w) + (j.val * w + k.val) - d * w =
            i * (d * w) + (j.val * w + k.val) := by
        rw [Nat.succ_mul]
        omega
      rw [List.getElem?_append_right hle, Line.issue_length, hsub, parity_succ]
      exact ih (!src) i hi

end PathPrinting.Bits
