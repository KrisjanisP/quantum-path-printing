module

public import PathPrinting.SortBook

@[expose] public section
namespace PathPrinting.Electrical.Board
open Balls.Table

variable {E : Type}

/-- Read one occupied slot by its one-based position. -/
def pickSlot {n : ℕ} (k : ℕ) (t : OrderBook n) : Option ℕ :=
  match k with
  | 0 => none
  | i + 1 => if h : i < n then (t.1 ⟨i,h⟩).map Fin.val else none

/-- Test for the index in the first `k` positions, ignoring vacancies. -/
def hasSlot {n : ℕ} (k : ℕ) (t : OrderBook n) (j : Fin n) : Bool :=
  Fin.foldl n (fun found i =>
    found || (decide (i.val < k) && decide ((t.1 i).map Fin.val = some j.val))) false

private theorem sortSlots_length (ω : ℕ → Option E) (n : ℕ) (cmp : ℕ → ℕ → Bool) :
    (sort cmp (indices ω n)).1.length ≤ n :=
  (sort_perm cmp (indices ω n)).length_eq.le.trans (indices_bound ω n)

theorem orderBook_cell (ω : ℕ → Option E) (n : ℕ) (cmp : ℕ → ℕ → Bool)
    (i : Fin n) :
    ((orderBook ω n cmp).1 i).map Fin.val = (sort cmp (indices ω n)).1[i.val]? := by
  rw [orderBook_eq]
  change (((sort cmp (indices ω n)).1[i.val]?).map (capNat n)).map Fin.val = _
  cases hi : (sort cmp (indices ω n)).1[i.val]? with
  | none => rfl
  | some a =>
    have ha := List.mem_of_getElem? hi
    have h := List.mem_range.mp (List.mem_filter.mp ((sort_perm cmp (indices ω n)).mem_iff.mp ha)).1
    simp [capNat, Nat.min_eq_left h.le]

theorem pickSlot_order (ω : ℕ → Option E) (n k : ℕ) (cmp : ℕ → ℕ → Bool) :
    pickSlot k (orderBook ω n cmp) = (pick ω n k cmp).1.map Prod.snd := by
  cases k with
  | zero => rfl
  | succ i =>
    by_cases h : i < n
    · simp only [pickSlot, dite_eq_left h, orderBook_cell, pick]
      cases (sort cmp (indices ω n)).1[i]? <;> rfl
    · have hnone := List.getElem?_eq_none ((sortSlots_length ω n cmp).trans (Nat.le_of_not_gt h))
      simp [pickSlot, pick, h, hnone]

private theorem foldl_slot_or {n : ℕ} (p : Fin n → Bool) (init : Bool) :
    Fin.foldl n (fun found i => found || p i) init = true ↔ init = true ∨ ∃ i, p i = true := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ, ih, Fin.exists_fin_succ, Bool.or_eq_true]
    exact or_assoc

theorem hasSlot_order (ω : ℕ → Option E) (n k : ℕ) (cmp : ℕ → ℕ → Bool) (j : Fin n) :
    hasSlot k (orderBook ω n cmp) j = true ↔ j.val ∈ (sort cmp (indices ω n)).1.take k := by
  simp only [hasSlot, foldl_slot_or, Bool.false_eq_true, false_or, Bool.and_eq_true,
    decide_eq_true_eq, orderBook_cell, List.mem_iff_getElem?, List.getElem?_take]
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨i.val, by simp [hi, he]⟩
  · rintro ⟨i,he⟩
    split at he
    next hi =>
      have hlen := (List.getElem?_eq_some_iff.mp he).choose
      exact ⟨⟨i,hlen.trans_le (sortSlots_length ω n cmp)⟩,hi,he⟩
    next => contradiction

end PathPrinting.Electrical.Board
