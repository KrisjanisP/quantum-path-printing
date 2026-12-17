module

public import PathPrinting.SortLive
public import PathPrinting.SortRow

@[expose] public section
namespace PathPrinting.Electrical.Board

variable {E : Type*} (ω : ℕ → Option E) (n k : ℕ) (cmp : ℕ → ℕ → Bool)

/-- Take a one-based order statistic. Return both the occurrence
prefix and its last index; keep the comparison count even on failure. -/
def pick : Option (List ℕ × ℕ) × ℕ :=
  let r := sort cmp (indices ω n)
  let ans := match k with
    | 0 => none
    | j+1 => r.1[j]?.map fun a => (r.1.take (j+1),a)
  (ans,r.2)

theorem pick_cost : 2*(pick ω n k cmp).2 ≤ n*(n-1) := by
  have hl := indices_bound ω n
  exact (sort_cost cmp _).trans (Nat.mul_le_mul hl (Nat.sub_le_sub_right hl 1))

theorem pick_none :
    (pick ω n k cmp).1 = none ↔ k = 0 ∨ (live ω n).card < k := by
  have hl := (sort_perm cmp (indices ω n)).length_eq.trans (indices_length ω n)
  cases k with
  | zero => simp [pick]
  | succ k =>
    by_cases h : k < (sort cmp (indices ω n)).1.length
    · simp [pick,← hl,h,Nat.not_lt_of_ge h]
    · simp [pick,List.getElem?_eq_none (le_of_not_gt h),← hl,Nat.lt_succ_of_le (le_of_not_gt h)]

private theorem prefix_top {l : List ℕ} (h : l.Nodup) {f : ℕ → ℝ}
    (hs : l.Pairwise (fun i j => f j ≤ f i)) {j : ℕ} (hj : j < l.length) :
    Top l.toFinset (l.take (j+1)).toFinset f (j+1) ∧
      l[j] ∈ (l.take (j+1)).toFinset ∧ ∀ i ∈ (l.take (j+1)).toFinset, f l[j] ≤ f i := by
  have hsplit : (l.take (j+1) ++ l.drop (j+1)).Pairwise (fun i j => f j ≤ f i) := by
    rw [List.take_append_drop]
    exact hs
  obtain ⟨hl,_,hcross⟩ := List.pairwise_append.mp hsplit
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro i hi
    exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hi))
  · rw [List.toFinset_card_of_nodup (h.sublist (List.take_sublist _ _)),
      List.length_take_of_le hj]
  · intro i hi x hx hnot
    have hm := List.mem_toFinset.mp hx
    rw [← List.take_append_drop (j+1) l,List.mem_append] at hm
    exact hcross i (List.mem_toFinset.mp hi) x (hm.resolve_left fun hx =>
      hnot (List.mem_toFinset.mpr hx))
  · rw [List.mem_toFinset,List.take_succ_eq_append_getElem hj,List.mem_append]
    exact Or.inr (List.mem_singleton_self _)
  · intro i hi
    rw [List.take_succ_eq_append_getElem hj] at hl hi
    rcases List.mem_append.mp (List.mem_toFinset.mp hi) with hi|hi
    · exact (List.pairwise_append.mp hl).2.2 i hi l[j] (by simp)
    · simp only [List.mem_singleton] at hi
      rw [hi]

/-- The same comparison routine handles descending bypass scores and,
by negation, ascending calibration scores. No injectivity of f. -/
theorem pick_spec (f : ℕ → ℝ) (hc : ∀ i j, cmp i j = true ↔ f j ≤ f i)
    (hk : 0 < k) (hm : k ≤ (live ω n).card) :
    ∃ t a, (pick ω n k cmp).1 = some (t,a) ∧ Top (live ω n) t.toFinset f k ∧
      a ∈ t.toFinset ∧ ∀ i ∈ t.toFinset, f a ≤ f i := by
  cases k with
  | zero => omega
  | succ j =>
    let l := (sort cmp (indices ω n)).1
    have hp : l.Perm (indices ω n) := sort_perm _ _
    have hd := hp.nodup_iff.mpr (indices_nodup ω n)
    have hs : l.Pairwise (fun i j => f j ≤ f i) :=
      (sort_ordered cmp (fun i j => by rw [hc,hc]; exact le_total _ _)
        (fun i j m h₁ h₂ => (hc i m).mpr (((hc j m).mp h₂).trans ((hc i j).mp h₁)))
        (indices ω n)).imp fun {i j} => (hc i j).mp
    have hj : j < l.length := by rw [hp.length_eq,indices_length]; exact hm
    have he : l.toFinset = live ω n := by
      ext i
      rw [List.mem_toFinset,hp.mem_iff,indices_mem]
    have hh := prefix_top hd hs hj
    rw [he] at hh
    refine ⟨l.take (j+1),l[j],?_,hh⟩
    change l[j]?.map _ = _
    rw [List.getElem?_eq_getElem hj]
    rfl

end PathPrinting.Electrical.Board
