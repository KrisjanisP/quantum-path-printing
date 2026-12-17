module

public import PathPrinting.SortTake
public import PathPrinting.SortCount

@[expose] public section
namespace PathPrinting.Electrical.Board

variable {E : Type*} (ω : ℕ → Option E) (n k : ℕ) (key : ℕ → ℕ)

/-- Store the exponent of B. A missing rank gives an empty list and
the default B = 1. The last field counts index comparisons. -/
def keep : (List ℕ × ℕ) × ℕ :=
  let r := pick ω n k fun i j => decide (key j ≤ key i)
  let ans := match r.1 with
    | none => ([],0)
    | some (t,m) => (t,key m + 2)
  (ans,r.2)

def decode (r : List ℕ × ℕ) : Finset ℕ × ℝ :=
  (r.1.toFinset,(2:ℝ)^r.2)

theorem keep_cost : 2*(keep ω n k key).2 ≤ n*(n-1) :=
  pick_cost ω n k (fun i j => decide (key j ≤ key i))

theorem keep_default (h : k = 0 ∨ (live ω n).card < k) :
    (keep ω n k key).1 = ([],0) := by
  simp only [keep,(pick_none ω n k _).mpr h]

theorem keep_spec (f : ℕ → ℝ) (hf : ∀ i, f i = (2:ℝ)^(key i))
    (hk : 0 < k) (hm : k ≤ (live ω n).card) :
    ∃ t m, decode (keep ω n k key).1 = (t,4*f m) ∧ Top (live ω n) t f k ∧
      m ∈ t ∧ ∀ i ∈ t, f m ≤ f i := by
  let cmp := fun i j => decide (key j ≤ key i)
  have hc : ∀ i j, cmp i j = true ↔ f j ≤ f i := by
    intro i j
    rw [hf,hf,pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)]
    exact decide_eq_true_iff
  obtain ⟨t,m,hpick,ht⟩ := pick_spec ω n k cmp f hc hk hm
  refine ⟨t.toFinset,m,?_,ht⟩
  unfold cmp at hpick
  simp only [keep,hpick,decode,hf,pow_add,Prod.mk.injEq,true_and]
  ring

theorem keep_scale (K : ℕ) (h : ∀ i, key i ≤ K) :
    (keep ω n k key).1.2 ≤ K+2 := by
  simp only [keep]
  split
  · exact Nat.zero_le _
  · exact Nat.add_le_add_right (h _) _

end PathPrinting.Electrical.Board
