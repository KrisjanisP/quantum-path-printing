module

public import PathPrinting.LightSelect
public import PathPrinting.SortRank
public import PathPrinting.BatchRun

@[expose] public section
namespace PathPrinting.Electrical.Board

variable {E : Type} {n K m : ℕ} (d : Fin n → Option E) (k : ℕ)

def entry (z : Fin n → Fin (m+1)) (i : ℕ) : ℕ :=
  if h : i < n then (z ⟨i,h⟩).val else 0

def cell (z : Fin n → Fin (K+1) → Fin (m+1)) (i j : ℕ) : ℕ :=
  if h : i < n then entry (z ⟨i,h⟩) j else 0

/-- Two deterministic kernels on finite counts. Neither needs edge
equality, real arithmetic, a witness, or an accuracy test. -/
def retainCounts (z : Fin n → Fin (K+1) → Fin (m+1)) :=
  keep (batchStream d) n k (fun i => powerKey K m (cell z i))

def rankCounts (z : Fin n → Fin (m+1)) :=
  cut (batchStream d) n k (entry z)

theorem retainCounts_eq (hm : 0 < m) (z : Fin n → Fin (K+1) → Fin (m+1)) :
    decode (retainCounts d k z).1 = retain (batchStream d) n k K
      (fun i j => if hi : i < n then if hj : j < K+1 then
        ((z ⟨i,hi⟩ ⟨j,hj⟩).val:ℝ)/m else 0 else 0) := by
  let a := fun i j => if hi : i < n then if hj : j < K+1 then
    ((z ⟨i,hi⟩ ⟨j,hj⟩).val:ℝ)/m else 0 else 0
  have hkey : (fun i => powerKey K m (cell z i)) =
      (fun i => scan K (smallAt a i)) := by
    funext i
    rw [powerKey_eq K hm,scan_eq]
    congr 1
    funext j
    have he : (cell z i j:ℝ)/m = a i j := by
      by_cases hi : i < n <;> by_cases hj : j < K+1 <;>
        simp only [cell,entry,a,hi,hj,↓reduceDIte,Nat.cast_zero,zero_div]
    rw [he]
    rfl
  rw [retainCounts,hkey]
  rfl

theorem rankCounts_eq (hm : 0 < m) (z : Fin n → Fin (m+1)) :
    (rankCounts d k z).1.map (fun v => (v:ℝ)/m) =
      rankAt (live (batchStream d) n) k
        (fun i => if h : i < n then ((z ⟨i,h⟩).val:ℝ)/m else 0) := by
  rw [rankCounts,cut_spec _ _ _ _ hm]
  congr 1
  funext i
  by_cases hi : i < n <;> simp [entry,hi]

theorem retainCounts_bound (z : Fin n → Fin (K+1) → Fin (m+1)) :
    (retainCounts d k z).1.2 ≤ K+2 ∧ 2*(retainCounts d k z).2 ≤ n*(n-1) :=
  ⟨keep_scale (batchStream d) n k _ K (fun _ => powerKey_le ..),
   keep_cost (batchStream d) n k _⟩

theorem rankCounts_bound (z : Fin n → Fin (m+1)) :
    (∀ v ∈ (rankCounts d k z).1, v ≤ m) ∧ 2*(rankCounts d k z).2 ≤ n*(n-1) := by
  refine ⟨?_,cut_cost (batchStream d) n k (entry z)⟩
  intro v hv
  simp only [rankCounts,cut,Option.mem_map] at hv
  obtain ⟨a,_,rfl⟩ := hv
  unfold entry
  split
  · exact Nat.le_of_lt_succ (Fin.isLt _)
  · exact Nat.zero_le _

end PathPrinting.Electrical.Board
