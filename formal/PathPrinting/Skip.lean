module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PathPrinting

theorem skip_count (V j : ℕ) (m : ℕ → ℕ)
    (pos : ∀ i, i < j → 0 < m i)
    (sub : ∀ i, i < j → m i ≤ V)
    (disjoint : 2 ≤ j → m 0 + m 1 ≤ V)
    (shrink : ∀ i, i+1 < j → m (i+1)*V < m i ^ 2) :
    j ≤ 2 + Nat.log 2 (Nat.log 2 V) := by
  by_cases hj : j ≤ 1
  · omega
  have hj2 : 2 ≤ j := by omega
  have hv : 0 < V := lt_of_lt_of_le (pos 0 (by omega)) (sub 0 (by omega))
  have h10 : m 1 < m 0 := by
    have hs := shrink 0 (by omega)
    have hb := sub 0 (by omega)
    have hp := pos 0 (by omega)
    nlinarith
  have hbase : m 1 * 2 ≤ V := by
    have hd := disjoint hj2
    omega
  have hb : ∀ i, i+1 < j → m (i+1) * 2^(2^i) ≤ V := by
    intro i
    induction i with
    | zero =>
      intro hi
      simpa using hbase
    | succ i ih =>
      intro hi
      have prev := ih (by omega)
      have hs := shrink (i+1) (by omega)
      have hsq : (m (i+1) * 2^(2^i))^2 ≤ V^2 :=
        Nat.pow_le_pow_left prev 2
      have hmul := Nat.mul_le_mul_right ((2^(2^i))^2) (Nat.le_of_lt hs)
      have hp : 2^(2^(i+1)) = (2^(2^i))^2 := by
        rw [pow_succ, pow_mul]
      rw [hp]
      apply Nat.le_of_mul_le_mul_left (c := V) _ hv
      calc
        V * (m (i+1+1) * (2^(2^i))^2) =
            (m (i+1+1) * V) * (2^(2^i))^2 := by ring
        _ ≤ m (i+1)^2 * (2^(2^i))^2 := hmul
        _ = (m (i+1) * 2^(2^i))^2 := by ring
        _ ≤ V^2 := hsq
        _ = V * V := by ring
  have hi : (j-2)+1 < j := by omega
  have hbound := hb (j-2) hi
  have hpow : 2^(2^(j-2)) ≤ V := by
    have hm := pos ((j-2)+1) hi
    nlinarith
  have hlog : 2^(j-2) ≤ Nat.log 2 V :=
    (Nat.le_log_iff_pow_le (by omega) (by omega)).2 hpow
  have hlogpos : Nat.log 2 V ≠ 0 := by
    have : 0 < 2^(j-2) := by positivity
    omega
  have hfinal : j-2 ≤ Nat.log 2 (Nat.log 2 V) :=
    (Nat.le_log_iff_pow_le (by omega) hlogpos).2 hlog
  omega

/-- A weighted finite-set instance of the skip bound. The strict skip
    inequality is stated without division, and forward containment supplies
    the adjacent-component shrink inequality. -/
theorem skip_count_components {α : Type*} [DecidableEq α]
    (univSet : Finset α) (j : ℕ) (D F : ℕ → Finset α) (capacity : α → ℕ)
    (positive : ∀ x ∈ univSet, 0 < capacity x)
    (nonempty : ∀ i, i < j → (D i).Nonempty)
    (contained : ∀ i, i < j → D i ⊆ univSet)
    (separate : 2 ≤ j → Disjoint (D 0) (D 1))
    (forward : ∀ i, i+1 < j → D (i+1) ⊆ F i)
    (skip : ∀ i, i+1 < j →
      (∑ x ∈ F i, capacity x) * (∑ x ∈ univSet, capacity x) <
        (∑ x ∈ D i, capacity x)^2) :
    j ≤ 2 + Nat.log 2 (Nat.log 2 (∑ x ∈ univSet, capacity x)) := by
  apply skip_count (∑ x ∈ univSet, capacity x) j (fun i => ∑ x ∈ D i, capacity x)
  · intro i hi
    exact Finset.sum_pos (fun x hx => positive x (contained i hi hx)) (nonempty i hi)
  · intro i hi
    exact Finset.sum_le_sum_of_subset (contained i hi)
  · intro hj
    have h := Finset.sum_le_sum_of_subset
      (Finset.union_subset (contained 0 (by omega)) (contained 1 (by omega)))
      (f := capacity)
    rw [Finset.sum_union (separate hj)] at h
    exact h
  · intro i hi
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset (forward i hi)))
      (skip i hi)

/-- At one level, pairwise comparable forward components satisfy the same
    bound without assuming that a path order has already been supplied. -/
theorem skip_finset {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (S : Finset ι) (V : Finset α) (D F : ι → Finset α) (capacity : α → ℕ)
    (positive : ∀ x ∈ V, 0 < capacity x)
    (nonempty : ∀ i ∈ S, (D i).Nonempty)
    (contained : ∀ i ∈ S, D i ⊆ V)
    (separate : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (skip : ∀ i ∈ S, (∑ x ∈ F i, capacity x) * (∑ x ∈ V, capacity x) <
      (∑ x ∈ D i, capacity x)^2)
    (comparable : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D i ⊆ F j ∨ D j ⊆ F i) :
    S.card ≤ 2 + Nat.log 2 (Nat.log 2 (∑ x ∈ V, capacity x)) := by
  classical
  by_cases hempty : S.Nonempty
  · obtain ⟨default, hdefault⟩ := hempty
    let vol : ι → ℕ := fun i => ∑ x ∈ D i, capacity x
    let cmp : ι → ι → Bool := fun a b => decide (vol b ≤ vol a)
    let l := S.toList.mergeSort cmp
    have hlen : l.length = S.card := by simp [l]
    have hmem : ∀ a, a ∈ l ↔ a ∈ S := by
      intro a
      simp [l]
    have hnodup : l.Nodup := by
      exact (List.mergeSort_perm S.toList cmp).nodup_iff.mpr (Finset.nodup_toList S)
    have hsorted : l.Pairwise (fun a b => vol b ≤ vol a) := by
      have h := List.pairwise_mergeSort (le := cmp)
        (by intro a b c hab hbc; simp only [cmp, decide_eq_true_eq] at *; omega)
        (by intro a b; simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; omega) S.toList
      simpa [l, cmp] using h
    let e : ℕ → ι := fun i => if hi : i < l.length then l.get ⟨i, hi⟩ else default
    have emem : ∀ i, i < S.card → e i ∈ S := by
      intro i hi
      have hil : i < l.length := by simpa [hlen] using hi
      apply (hmem _).mp
      simp [e, hil]
    have ene : ∀ i k, i < S.card → k < S.card → i ≠ k → e i ≠ e k := by
      intro i k hi hk hik he
      have hil : i < l.length := by simpa [hlen] using hi
      have hkl : k < l.length := by simpa [hlen] using hk
      have he' : l.get ⟨i, hil⟩ = l.get ⟨k, hkl⟩ := by simpa [e, hil, hkl] using he
      have := hnodup.get_inj_iff.mp he'
      exact hik (congrArg Fin.val this)
    have evol : ∀ i k, i < k → k < S.card → vol (e k) ≤ vol (e i) := by
      intro i k hik hk
      have hil : i < l.length := by rw [hlen]; omega
      have hkl : k < l.length := by simpa [hlen] using hk
      have hs := hsorted.rel_get_of_lt (a := ⟨i, hil⟩) (b := ⟨k, hkl⟩) hik
      simpa [e, hil, hkl] using hs
    have strict : ∀ a ∈ S, ∀ b ∈ S, D a ⊆ F b → vol a < vol b := by
      intro a ha b hb hab
      have hp : 0 < vol b := Finset.sum_pos
        (fun x hx => positive x (contained b hb hx)) (nonempty b hb)
      have hbV : vol b ≤ ∑ x ∈ V, capacity x := Finset.sum_le_sum_of_subset (contained b hb)
      have haF : vol a ≤ ∑ x ∈ F b, capacity x := Finset.sum_le_sum_of_subset hab
      have hs := skip b hb
      change _ * _ < vol b ^ 2 at hs
      nlinarith
    apply skip_count_components V S.card (fun i => D (e i)) (fun i => F (e i)) capacity positive
    · intro i hi; exact nonempty (e i) (emem i hi)
    · intro i hi; exact contained (e i) (emem i hi)
    · intro hj
      exact separate (e 0) (emem 0 (by omega)) (e 1) (emem 1 (by omega))
        (ene 0 1 (by omega) (by omega) (by omega))
    · intro i hi
      have hmi := emem i (by omega)
      have hmj := emem (i+1) hi
      have hne := ene i (i+1) (by omega) hi (by omega)
      rcases comparable (e i) hmi (e (i+1)) hmj hne with h | h
      · have := strict (e i) hmi (e (i+1)) hmj h
        have := evol i (i+1) (by omega) hi
        omega
      · exact h
    · intro i hi; exact skip (e i) (emem i (by omega))
  · have : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hempty)
    omega

end PathPrinting
