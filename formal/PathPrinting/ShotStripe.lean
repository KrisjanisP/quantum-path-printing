module

public import PathPrinting.SortApply

@[expose] public section
namespace PathPrinting.Electrical.Board

def visit {K : ℕ} (s j : Fin (K+1)) (hit : Bool) : Fin (K+1) :=
  if hit then min s j else s

def updateKey {K m : ℕ} (s j : Fin (K+1)) (x : Fin (m+1)) : Fin (K+1) :=
  visit s j (decide (5*m < 12*x.val))

def keyOf {K m : ℕ} (z : Fin (K+1) → Fin (m+1)) : Fin (K+1) :=
  (List.finRange (K+1)).foldl (fun s j => updateKey s j (z j)) (Fin.last K)

variable {K m : ℕ}

private theorem foldKey_le_start (z : Fin (K+1) → Bool)
    (l : List (Fin (K+1))) (s : Fin (K+1)) :
    l.foldl (fun s j => visit s j (z j)) s ≤ s := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons j l ih =>
    rw [List.foldl_cons]
    apply (ih (visit s j (z j))).trans
    unfold visit
    split
    · exact min_le_left _ _
    · exact le_rfl

private theorem foldKey_le_hit (z : Fin (K+1) → Bool)
    (l : List (Fin (K+1))) (s j : Fin (K+1)) (hj : j ∈ l)
    (hh : z j = true) :
    l.foldl (fun s j => visit s j (z j)) s ≤ j := by
  induction l generalizing s with
  | nil => simp at hj
  | cons a l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hj with rfl | hj
    · exact (foldKey_le_start z l _).trans (by simp [visit, hh])
    · exact ih _ hj

private theorem le_foldKey (z : Fin (K+1) → Bool)
    (l : List (Fin (K+1))) (s b : Fin (K+1)) (hs : b ≤ s)
    (hh : ∀ j ∈ l, z j = true → b ≤ j) :
    b ≤ l.foldl (fun s j => visit s j (z j)) s := by
  induction l generalizing s with
  | nil => exact hs
  | cons a l ih =>
    rw [List.foldl_cons]
    refine ih _ ?_ (fun j hj => hh j (List.mem_cons_of_mem _ hj))
    unfold visit
    split
    · rename_i ha
      exact le_min hs (hh a (List.mem_cons_self ..) ha)
    · exact hs

theorem visit_eq (z : Fin (K+1) → Bool) (test : ℕ → Bool)
    (htest : ∀ j : Fin (K+1), test j.val = z j) :
    ((List.finRange (K+1)).foldl (fun s j => visit s j (z j)) (Fin.last K)).val =
      firstIndex K test := by
  have hb := firstIndex_le K test
  let b : Fin (K+1) := ⟨firstIndex K test, Nat.lt_succ_of_le hb⟩
  apply Nat.le_antisymm
  · rcases firstIndex_hit_or_default K test with hh | hd
    · exact foldKey_le_hit z _ _ b (List.mem_finRange b) ((htest b).symm.trans hh)
    · rw [hd]
      exact foldKey_le_start z _ (Fin.last K)
  · refine le_foldKey z _ _ b hb ?_
    intro j _ hj
    change firstIndex K test ≤ j.val
    by_contra hn
    have hp := firstIndex_previous K test (Nat.lt_of_not_ge hn)
    simp [htest j,hj] at hp

theorem keyOf_eq (z : Fin (K+1) → Fin (m+1)) :
    (keyOf z).val = powerKey K m (entry z) := by
  rw [powerKey,scan_eq]
  apply visit_eq (fun j => decide (5*m < 12*(z j).val))
  intro j
  simp [entry,j.isLt]

def keepKeys {E : Type} {n K : ℕ} (d : Fin n → Option E) (k : ℕ)
    (v : Fin n → Fin (K+1)) :=
  keep (batchStream d) n k (fun i => if h : i < n then (v ⟨i,h⟩).val else K)

theorem keepKeys_eq {E : Type} {n : ℕ} (d : Fin n → Option E) (k : ℕ)
    (z : Fin n → Fin (K+1) → Fin (m+1)) :
    keepKeys d k (fun i => keyOf (z i)) = retainCounts d k z := by
  unfold keepKeys retainCounts
  congr 1
  funext i
  by_cases hi : i < n
  · have hc : cell z i = entry (z ⟨i,hi⟩) := by
      funext j
      simp [cell, hi]
    simpa only [hi, ↓reduceDIte, hc] using keyOf_eq (z ⟨i,hi⟩)
  · have hnone : (List.range K).find? (fun j => decide (5*m < 12*cell z i j)) = none :=
      List.find?_range_eq_none.mpr (by intro j _; simp [cell, hi])
    simp only [hi, ↓reduceDIte, powerKey, scan, hnone, Option.getD_none]

end PathPrinting.Electrical.Board
