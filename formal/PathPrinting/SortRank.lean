module

public import PathPrinting.SortTake
public import PathPrinting.AdmitRank

@[expose] public section
namespace PathPrinting.Electrical

variable {ι : Type*} {s : Finset ι} {k : ℕ} {f : ι → ℝ} {a b : ℝ}

theorem Ranked.unique (ha : Ranked s k f a) (hb : Ranked s k f b) : a = b := by
  obtain ⟨u,hu,hu',h₁⟩ := ha.attained
  obtain ⟨t,ht,ht',h₂⟩ := hb.attained
  exact le_antisymm (ha.least t ht ht'.ge _ h₂) (hb.least u hu hu'.ge _ h₁)

theorem rankAt_none (s : Finset ι) (k : ℕ) (f : ι → ℝ) :
    rankAt s k f = none ↔ k = 0 ∨ s.card < k := by
  constructor
  · intro hn
    by_contra! h
    obtain ⟨_,he,_⟩ := rankAt_spec s k f (Nat.pos_of_ne_zero h.1) h.2
    rw [hn] at he
    contradiction
  · intro h
    have he : ¬∃ v, Ranked s k f v := by
      rintro ⟨v,hv⟩
      rcases h with rfl|hs
      · have := hv.least ∅ (Finset.empty_subset _) (Nat.zero_le _) (v-1) (by simp)
        linarith
      · obtain ⟨t,ht,ht',_⟩ := hv.attained
        exact hs.not_ge (ht' ▸ Finset.card_le_card ht)
    simp [rankAt,he]

namespace Board

variable {E : Type*} (ω : ℕ → Option E) (n k : ℕ) (hits : ℕ → ℕ)

/-- The threshold crosses the row boundary as a single integer count.
The count of comparisons is an observation of the computation. -/
def cut : Option ℕ × ℕ :=
  let r := pick ω n k fun i j => decide (hits i ≤ hits j)
  (r.1.map (fun z => hits z.2),r.2)

theorem cut_cost : 2*(cut ω n k hits).2 ≤ n*(n-1) :=
  pick_cost ω n k (fun i j => decide (hits i ≤ hits j))

theorem cut_spec {m : ℕ} (hm : 0 < m) :
    (cut ω n k hits).1.map (fun a => (a:ℝ)/m) =
      rankAt (live ω n) k (fun i => (hits i:ℝ)/m) := by
  let cmp := fun i j => decide (hits i ≤ hits j)
  let f := fun i => (hits i:ℝ)/m
  have hc : ∀ i j, cmp i j = true ↔ -f j ≤ -f i := by
    intro i j
    rw [neg_le_neg_iff]
    simp only [cmp,f,decide_eq_true_eq,div_le_div_iff_of_pos_right
      (show (0:ℝ) < m by exact_mod_cast hm),Nat.cast_le]
  by_cases h : k = 0 ∨ (live ω n).card < k
  · rw [(rankAt_none _ _ _).mpr h]
    dsimp only [cut]
    rw [(pick_none ω n k _).mpr h]
    rfl
  push Not at h
  obtain ⟨t,a,ha,ht,hat,hmax⟩ :=
    pick_spec ω n k cmp (fun j => -f j) hc (Nat.pos_of_ne_zero h.1) h.2
  have hv : Ranked (live ω n) k f (f a) :=
    Ranked.of_top ht hat (fun i hi => neg_le_neg_iff.mp (hmax i hi))
  obtain ⟨v,he,hv'⟩ := rankAt_spec _ _ f (Nat.pos_of_ne_zero h.1) h.2
  rw [← hv.unique hv'] at he
  unfold cmp at ha
  simp only [cut,ha,Option.map_some]
  exact he.symm

end Board
end PathPrinting.Electrical
