module

public import PathPrinting.NeighborList
public import Mathlib.Data.Finset.Sort

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph Paid

def sweep {V : Type} (ask : Fresh V) (A : ℕ) :
    List V → Finset V → Paid (Option (Finset V))
  | [], S => ret (clip A S)
  | v :: l, S => (grow ask v A (A+1) S).seq fun q =>
      match q with
      | none => ret none
      | some S' => sweep ask A l S'

def layer {V : Type} [LinearOrder V] (ask : Fresh V) (A : ℕ) (S : Finset V) :=
  sweep ask A (S.sort (· ≤ ·)) S

def collected {V : Type} [Fintype V] (G : SimpleGraph V)
    (l : List V) (S : Finset V) : Finset V := by
  classical
  exact S ∪ Finset.univ.filter (fun u => ∃ v ∈ l, G.Adj v u)

theorem sweep_spec {V : Type} [Fintype V] {G : SimpleGraph V} {ask : Fresh V}
    {l : List V} {S : Finset V} {A : ℕ} {T δ : ℝ}
    (ht : 0 ≤ T) (hd : 0 ≤ δ)
    (ha : ∀ v ∈ l, ∀ U, Meets (ask v U) (Found G v U) T δ) :
    Meets (sweep ask A l S) (fun q => q = clip A (collected G l S))
      ((l.length : ℝ) * (A+1) * T) ((l.length : ℝ) * (A+1) * δ) := by
  classical
  induction l generalizing S with
  | nil =>
    simpa [sweep, collected] using
      (ret_meets (P := fun q => q = clip A S) rfl (le_refl 0) (le_refl 0))
  | cons v l ih =>
    have he : collected G l (addNeighbors G v S) = collected G (v :: l) S := by
      ext u
      simp only [collected, addNeighbors, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, List.mem_cons]
      aesop
    have hsub : addNeighbors G v S ⊆ collected G (v :: l) S := by
      rw [← he]
      exact Finset.subset_union_left
    have hp := grow_spec (G := G) (ask := ask) (v := v) (A := A)
      (k := A+1) (S := S) ht hd (ha v (by simp)) (by omega)
    have htail : 0 ≤ (l.length : ℝ) * (A+1) * δ := by positivity
    have hs := hp.seq htail (s := (l.length : ℝ) * (A+1) * T)
      (f := fun q => match q with
        | none => ret none
        | some S' => sweep ask A l S')
      (R := fun q => q = clip A (collected G (v :: l) S)) (by
        intro q hq
        cases q with
        | none =>
          have hn : A < (addNeighbors G v S).card := by
            by_contra h
            have hc : (addNeighbors G v S).card ≤ A := Nat.le_of_not_gt h
            simp [clip, hc] at hq
          have hn' := lt_of_lt_of_le hn (Finset.card_le_card hsub)
          apply ret_meets
          · simp [clip, Nat.not_le.mpr hn']
          · positivity
          · exact htail
        | some S' =>
          have hc : (addNeighbors G v S).card ≤ A := by
            by_contra h
            simp [clip, Nat.not_le.mpr (Nat.lt_of_not_ge h)] at hq
          have hs' : S' = addNeighbors G v S := by simpa [clip, hc] using hq
          subst S'
          simpa only [he] using
            (ih (S := addNeighbors G v S) (fun w hw => ha w (by simp [hw]))))
    simpa only [sweep, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm] using hs

theorem layer_spec {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {ask : Fresh V} {S : Finset V} {A : ℕ} {T δ : ℝ}
    (ht : 0 ≤ T) (hd : 0 ≤ δ) (hc : S.card ≤ A)
    (ha : ∀ v ∈ S, ∀ U, Meets (ask v U) (Found G v U) T δ) :
    Meets (layer ask A S) (fun q => q = clip A (expand G S))
      ((A:ℝ)*(A+1)*T) ((A:ℝ)*(A+1)*δ) := by
  classical
  have he : collected G (S.sort (· ≤ ·)) S = expand G S := by
    ext u
    simp [collected, expand]
  have hs := sweep_spec (G := G) (ask := ask) (l := S.sort (· ≤ ·))
    (S := S) (A := A) ht hd (by simpa using ha)
  rw [he] at hs
  apply hs.weaken (fun _ h => h)
  · simp only [Finset.length_sort]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)) ht
  · simp only [Finset.length_sort]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)) hd

theorem sweep_card {V : Type} {ask : Fresh V} {A : ℕ} {l : List V}
    {S U : Finset V} {n : ℕ}
    (h : (some U, n) ∈ (sweep ask A l S).support) : U.card ≤ A := by
  classical
  induction l generalizing S n with
  | nil =>
    simp only [sweep] at h
    have he : (some U, n) = (clip A S, 0) := by simpa [ret] using h
    have he' := congrArg Prod.fst he
    dsimp at he'
    by_cases hc : S.card ≤ A
    · simp [clip, hc] at he'
      simpa [he'] using hc
    · simp [clip, hc] at he'
  | cons v l ih =>
    simp only [sweep] at h
    obtain ⟨a, ha, hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨b, hb, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
    cases a with
    | mk q charge =>
      cases q with
      | none =>
        have hb' : b = (none, 0) := by simpa [ret] using hb
        subst b
        simp at he
      | some S' =>
        cases b with
        | mk r cost =>
          simp only [Prod.mk.injEq] at he
          rw [he.1] at hb
          exact ih hb

theorem layer_card {V : Type} [LinearOrder V] {ask : Fresh V} {A : ℕ}
    {S U : Finset V} {n : ℕ}
    (h : (some U, n) ∈ (layer ask A S).support) : U.card ≤ A :=
  sweep_card h

end PathPrinting.Balls
