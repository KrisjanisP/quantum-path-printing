module

public import PathPrinting.InspectLength

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open SimpleGraph Finset

def close (R i j : ℕ) := j < i+R ∧ i < j+R

instance (R i j : ℕ) : Decidable (close R i j) := by unfold close; infer_instance

def Sparse (s : Finset ℕ) (R N : ℕ) :=
  ∀ i, (s.filter (close R i)).card ≤ N

variable {s : Finset ℕ} {R N : ℕ}

/-- Every point sees only the exceptional starts close to a branch
or terminal and one more window around its own projection. -/
theorem Sparse.overlap (h : Sparse s R N) (K : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (k : ℕ)
    (hs : ∀ i ∈ s, f i ≠ 0 → ∃ j ∈ insert k K, close R j i) :
    ∑ i ∈ s, (f i)^2 ≤ (((K.card+1)*N:ℕ):ℝ) := by
  let t := s.filter (fun i => f i ≠ 0)
  have hu : t ⊆ (insert k K).biUnion (fun j => s.filter (close R j)) := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    obtain ⟨j,hj,hij⟩ := hs i hi hn
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,hij⟩⟩
  have hc : t.card ≤ (K.card+1)*N := by
    apply (card_le_card hu).trans
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun j _ => h j)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_insert_le _ _)
  calc
    _ = ∑ i ∈ t, (f i)^2 := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi hn
      have h0 := of_not_not fun h' => hn (mem_filter.mpr ⟨hi,h'⟩)
      simp [h0]
    _ ≤ ∑ _i ∈ t, (1:ℝ) := by
      refine sum_le_sum fun i _ => ?_
      nlinarith [(hf i).1,(hf i).2]
    _ ≤ _ := by simpa using (Nat.cast_le (α := ℝ)).mpr hc

variable {V : Type} {T : SimpleGraph V} {a b : V} {p : T.Walk a b}

/-- Only used to index the proof profiles. -/
def index (p : T.Walk a b) (v : V) : ℕ := by
  classical
  exact if h : v ∈ p.support then (Walk.mem_support_iff_exists_getVert.mp h).choose else 0

theorem index_at (hp : p.IsPath) {i : ℕ} (hi : i ≤ p.length) :
    index p (p.getVert i) = i := by
  have hv := p.getVert_mem_support i
  rw [index,dite_eq_left hv]
  have h := (Walk.mem_support_iff_exists_getVert.mp hv).choose_spec
  exact hp.getVert_injOn h.2 hi h.1

theorem index_spec {v : V} (hv : v ∈ p.support) :
    p.getVert (index p v) = v ∧ index p v ≤ p.length := by
  rw [index,dite_eq_left hv]
  exact (Walk.mem_support_iff_exists_getVert.mp hv).choose_spec

end PathPrinting.Blocks.Inspection
