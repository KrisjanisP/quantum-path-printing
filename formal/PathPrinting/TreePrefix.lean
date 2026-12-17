module

public import PathPrinting.TimedTree
public import PathPrinting.Schedule

@[expose] public section
noncomputable section
namespace PathPrinting.Tree

variable {Ω : Type} {q : Menu Ω} {k : ℕ}

def scan (f : Fin (k+1) → Ω → ℝ) (d : Fin (k+1) → Ω → ℕ)
    (t : ℝ) : List (Fin (k+1)) → Ω → Option (Fin (k+1)) × ℕ
  | [], _ => (none, 0)
  | i :: l, w =>
      if f i w ≤ t then (some i, d i w)
      else ((scan f d t l w).1, d i w + (scan f d t l w).2)

private theorem scan_tree {f : Fin (k+1) → Ω → ℝ} {d : Fin (k+1) → Ω → ℕ}
    (h : ∀ i, Tree q (fun w => (f i w,d i w)) (d i))
    (t : ℝ) (l : List (Fin (k+1))) :
    Tree q (scan f d t l) (fun w => (scan f d t l w).2) := by
  induction l with
  | nil => exact Tree.pure _
  | cons i l ih =>
    let next : (ℝ × ℕ) → Ω → Option (Fin (k+1)) × ℕ := fun x w =>
      if x.1 ≤ t then (some i, x.2)
      else ((scan f d t l w).1, x.2 + (scan f d t l w).2)
    have hn (x : ℝ × ℕ) :
        Tree q (next x) (fun w => if x.1 ≤ t then 0 else (scan f d t l w).2) := by
      by_cases hx : x.1 ≤ t
      · simpa [next, hx] using
          (Tree.pure (some i, x.2) : Tree q (fun _ : Ω => (some i, x.2)) (fun _ => 0))
      · simpa [next, hx] using ih.map (fun y => (y.1, x.2 + y.2))
    have hb := Tree.bind next
      (fun x w => if x.1 ≤ t then 0 else (scan f d t l w).2) (h i) hn
    convert hb using 1
    · funext w
      simp [next, scan]
    · funext w
      simp only [scan]
      split <;> simp_all

private theorem scan_hit (f : Fin (k+1) → Ω → ℝ) (d : Fin (k+1) → Ω → ℕ)
    (t : ℝ) (w : Ω) (i : Fin (k+1)) (hi : f i w ≤ t) (hp : ∀ j < i, ¬ f j w ≤ t)
    (l : List (Fin (k+1))) (hl : l.Pairwise (· < ·)) (hm : i ∈ l) :
    scan f d t l w = (some i,∑ j ∈ l.toFinset.filter (· ≤ i), d j w) := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    obtain ⟨hlt,ho⟩ := List.pairwise_cons.mp hl
    rcases List.mem_cons.mp hm with rfl | hin
    · have he : l.toFinset.filter (· ≤ i) = ∅ := by
        ext z
        simp only [Finset.mem_filter,List.mem_toFinset,Finset.notMem_empty,iff_false]
        exact fun h => (hlt z h.1).not_ge h.2
      simp [scan,hi,Finset.filter_insert,he]
    · have hji := hlt i hin
      have hn : j ∉ l.toFinset := fun h =>
        (lt_irrefl j) (hlt j (List.mem_toFinset.mp h))
      have hn' : j ∉ l.toFinset.filter (· ≤ i) := fun h => hn (Finset.mem_filter.mp h).1
      simp only [scan,ite_eq_right (hp _ hji),ih ho hin,List.toFinset_cons,
        Finset.filter_insert,ite_eq_left hji.le,Finset.sum_insert hn']

private theorem scan_none (f : Fin (k+1) → Ω → ℝ) (d : Fin (k+1) → Ω → ℕ)
    (t : ℝ) (w : Ω) (hp : ∀ j, ¬ f j w ≤ t) (l : List (Fin (k+1))) (hl : l.Nodup) :
    scan f d t l w = (none,∑ j ∈ l.toFinset, d j w) := by
  induction l with
  | nil => simp [scan]
  | cons i l ih =>
    obtain ⟨hn,ho⟩ := List.nodup_cons.mp hl
    simp [scan,hp,ih ho,Finset.sum_insert,hn]

/-- The same ordered scan is used by the decision-tree and
single-use implementations. A miss pays for all rows. -/
theorem scan_eq (f : Fin (k+1) → Ω → ℝ) (d : Fin (k+1) → Ω → ℕ) (t : ℝ) :
    let j := fun w => Schedule.first (K := k) (fun z => f z.1 w) t
    let cost := fun w => ∑ i ∈ Finset.Iic ((j w).getD (Fin.last k)), d i w
    scan f d t (List.finRange (k+1)) = fun w => (j w,cost w) := by
  intro j cost
  let l := List.finRange (k+1)
  have eq : scan f d t l = fun w => (j w,cost w) := by
    funext w
    let S := Schedule.accepted (K := k) (fun z => f z.1 w) t
    have mem (i : Fin (k+1)) : i ∈ S ↔ f i w ≤ t := by simp [S,Schedule.accepted]
    by_cases hn : S.Nonempty
    · let i := S.min' hn
      have he : j w = some i := by unfold j Schedule.first; rw [dite_eq_left hn]
      have hp (z) (hz : z < i) (h : f z w ≤ t) := hz.not_ge (Finset.min'_le S z ((mem z).mpr h))
      have hf : l.toFinset.filter (· ≤ i) = Finset.Iic i := by ext; simp [l]
      rw [scan_hit f d t w i ((mem i).mp (Finset.min'_mem _ _)) hp l
        (List.pairwise_lt_finRange _) (List.mem_finRange _),hf]
      simp only [cost,he,Option.getD_some]
    · have he : j w = none := by unfold j Schedule.first; rw [dite_eq_right hn]
      have hf : l.toFinset = Finset.Iic (Fin.last k) := by
        ext i
        simp only [List.mem_toFinset,Finset.mem_Iic]
        exact iff_of_true (List.mem_finRange _) (Fin.le_last _)
      rw [scan_none f d t w (fun z hz => hn ⟨z,(mem z).mpr hz⟩) l (List.nodup_finRange _),hf]
      simp only [cost,he,Option.getD_none]
  exact eq

/-- Every row can have its own adaptive price. The scan passes that
price along with the reply, and charges only through the first hit. -/
theorem first {f : Fin (k+1) → Ω → ℝ} {d : Fin (k+1) → Ω → ℕ}
    (h : ∀ i, Tree q (fun w => (f i w,d i w)) (d i)) (t : ℝ) :
    let j := fun w => Schedule.first (K := k) (fun z => f z.1 w) t
    let cost := fun w => ∑ i ∈ Finset.Iic ((j w).getD (Fin.last k)), d i w
    Tree q (fun w => (j w,cost w)) cost := by
  have ht := scan_tree h t (List.finRange (k+1))
  rw [scan_eq] at ht
  exact ht

end PathPrinting.Tree
