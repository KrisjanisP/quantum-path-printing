module

public import PathPrinting.Restore

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph SeedWalk Hash Finset
variable {V : Type} {G : SimpleGraph V}

def lastActive (i t : ℕ) := if t = 0 then i else min i (t-1)

theorem reject_last (Q : CutPlan G) (σ : Q.Seeds)
    (hm : ∀ i j, i ≤ j → ∀ k e, Q.hit σ i k e → Q.hit σ j k e)
    (A : Q.Stamps) (e : Sym2 V) (i : ℕ) :
    Q.reject σ A e i = true ↔ ∃ k, Q.hit σ (lastActive i (A k)) k e := by
  classical
  induction i with
  | zero => simp [reject, cuts, lastActive]
  | succ i ih =>
    rw [reject, Bool.or_eq_true, ih, decide_eq_true_eq]
    simp only [cuts, Set.mem_ofPred_eq, marked, rewind]
    have active (k : Fin Q.L) :
        (if A k ≤ i+1 then A k else 0) = 0 ↔ A k = 0 ∨ i+1 < A k := by
      split <;> omega
    have last (k : Fin Q.L) (h : A k = 0 ∨ i+1 < A k) :
        lastActive (i+1) (A k) = i+1 := by
      rcases h with h | h
      · simp [lastActive, h]
      · have hn : A k ≠ 0 := by omega
        simp only [lastActive, hn, ↓reduceIte]
        exact Nat.min_eq_left (by omega)
    constructor
    · rintro (⟨k, hk⟩ | ⟨k, ha, hk⟩)
      · refine ⟨k, hm _ _ ?_ _ _ hk⟩
        unfold lastActive
        split <;> omega
      · refine ⟨k, ?_⟩
        have ha' : (if A k ≤ i+1 then A k else 0) = 0 := by simpa using ha
        simpa [last k ((active k).mp ha')] using hk
    · rintro ⟨k, hk⟩
      by_cases ha : A k = 0 ∨ i+1 < A k
      · right
        refine ⟨k, ?_, ?_⟩
        · simpa using (active k).mpr ha
        · simpa [last k ha] using hk
      · left
        refine ⟨k, ?_⟩
        have heq : lastActive (i+1) (A k) = lastActive i (A k) := by
          have hn : A k ≠ 0 := by omega
          simp only [lastActive, hn, ↓reduceIte]
          omega
        simpa [heq] using hk

variable [Fintype V] {s t : V}

theorem scheme_hit_mono (p : G.Walk s t) (T a : ℕ)
    (σ : (scheme p T a).Seeds) {i j : ℕ} (h : i ≤ j) (k e) :
    (scheme p T a).hit σ i k e → (scheme p T a).hit σ j k e := by
  have hd : (scheme p T a).h j ≤ (scheme p T a).h i := by
    change scale _ _ j ≤ scale _ _ i
    unfold scale
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ h) _)
  have hp : 0 < (scheme p T a).h j := by
    change 0 < scale _ _ j
    unfold scale
    positivity
  simp only [hit, bucket, threshold, mem_filter, mem_univ, true_and]
  exact fun hh => lt_of_lt_of_le hh (Nat.div_le_div_left hd hp)

theorem scheme_hit_min (p : G.Walk s t) (T a : ℕ)
    (hn : 4 ≤ Nat.clog 2 (Fintype.card V))
    (σ : (scheme p T a).Seeds) (i k e) :
    (scheme p T a).hit σ (min i (scheme p T a).m) k e ↔
      (scheme p T a).hit σ i k e := by
  let Q := scheme p T a
  change Q.hit σ (min i Q.m) k e ↔ Q.hit σ i k e
  have hj := (baseLog_spec (Fintype.card V) hn).1
  have hend : Q.h Q.m = 1 := by
    exact (scale_spec _ _ _ hj (le_refl _)).2.2.2.2
  have hd (x y : ℕ) (h : x ≤ y) : Q.h y ≤ Q.h x := by
    change scale _ _ y ≤ scale _ _ x
    unfold scale
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ h) _)
  have hp (x : ℕ) : 0 < Q.h x := by
    change 0 < scale _ _ x
    unfold scale
    positivity
  by_cases hi : i ≤ Q.m
  · simp [Nat.min_eq_left hi]
  · have he : Q.h i = Q.h Q.m := by
      have := hd Q.m i (by omega)
      have := hp i
      omega
    have hh : Q.hit σ Q.m k e ↔ Q.hit σ i k e := by
      simp only [hit, bucket, he]
    simpa [Nat.min_eq_right (by omega : Q.m ≤ i)] using hh

theorem scheme_reject_last (p : G.Walk s t) (T a : ℕ)
    (hn : 4 ≤ Nat.clog 2 (Fintype.card V))
    (σ : (scheme p T a).Seeds) (A : (scheme p T a).Stamps)
    (e : Sym2 V) (i : ℕ) :
    (scheme p T a).reject σ A e i = true ↔
      ∃ k, (scheme p T a).hit σ (min (lastActive i (A k)) (scheme p T a).m) k e := by
  rw [reject_last _ σ (fun _ _ h => scheme_hit_mono p T a σ h)]
  exact exists_congr fun k => (scheme_hit_min p T a hn σ _ k e).symm

end PathPrinting.Forest.CutPlan
