module

public import PathPrinting.BallBase
public import PathPrinting.Paid

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph Paid

abbrev Fresh (V : Type) := V → Finset V → Paid (Option V)

def Found {V : Type} (G : SimpleGraph V) (v : V) (S : Finset V) : Option V → Prop
  | none => ∀ u, G.Adj v u → u ∈ S
  | some u => G.Adj v u ∧ u ∉ S

def clip {V : Type} (A : ℕ) (S : Finset V) :=
  if S.card ≤ A then some S else none

def addNeighbors {V : Type} [Fintype V] (G : SimpleGraph V) (v : V)
    (S : Finset V) : Finset V := by
  classical
  exact S ∪ Finset.univ.filter (fun u => G.Adj v u)

open Classical in
def grow {V : Type} (ask : Fresh V) (v : V) (A : ℕ) :
    ℕ → Finset V → Paid (Option (Finset V))
  | 0, _ => Paid.ret none
  | k+1, S => if A < S.card then Paid.ret none else
      Paid.seq (ask v S) fun q => match q with
        | none => Paid.ret (some S)
        | some u => grow ask v A k (insert u S)

theorem grow_spec {V : Type} [Fintype V] {G : SimpleGraph V} {ask : Fresh V}
    {v : V} {A k : ℕ} {S : Finset V} {T δ : ℝ} (ht : 0 ≤ T) (hd : 0 ≤ δ)
    (hask : ∀ s, Meets (ask v s) (Found G v s) T δ)
    (hk : A < S.card+k) :
    Meets (grow ask v A k S) (fun q => q = clip A (addNeighbors G v S))
      (k*T) (k*δ) := by
  classical
  induction k generalizing S with
  | zero =>
    have hc : A < (addNeighbors G v S).card :=
      lt_of_lt_of_le (by simpa using hk) (Finset.card_le_card (Finset.subset_union_left))
    simp only [grow, Nat.cast_zero, zero_mul]
    apply ret_meets
    · simp [clip, Nat.not_le.mpr hc]
    · exact le_rfl
    · exact le_rfl
  | succ k ih =>
    simp only [grow]
    split
    · rename_i h
      have hc : A < (addNeighbors G v S).card :=
        lt_of_lt_of_le h (Finset.card_le_card Finset.subset_union_left)
      apply ret_meets
      · simp [clip, Nat.not_le.mpr hc]
      · positivity
      · positivity
    · rename_i h
      have hA : S.card ≤ A := Nat.le_of_not_gt h
      have hn : (k : ℝ) * δ ≥ 0 := mul_nonneg (Nat.cast_nonneg _) hd
      have hs := (hask S).seq hn (s := (k : ℝ)*T)
        (f := fun q => match q with
          | none => Paid.ret (some S)
          | some u => grow ask v A k (insert u S))
        (R := fun q => q = clip A (addNeighbors G v S)) (by
          intro q hq
          cases q with
          | none =>
            have he : addNeighbors G v S = S := by
              ext x
              simp only [addNeighbors, Finset.mem_union, Finset.mem_filter,
                Finset.mem_univ, true_and]
              exact or_iff_left_of_imp (hq x)
            apply ret_meets
            · simp [he, clip, hA]
            · positivity
            · exact hn
          | some u =>
            have he : addNeighbors G v (insert u S) = addNeighbors G v S := by
              ext x
              simp only [addNeighbors, Finset.mem_union, Finset.mem_insert,
                Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ((rfl | hx) | hx)
                · exact Or.inr hq.1
                · exact Or.inl hx
                · exact Or.inr hx
              · rintro (hx | hx)
                · exact Or.inl (Or.inr hx)
                · exact Or.inr hx
            have hk' : A < (insert u S).card + k := by
              rw [Finset.card_insert_of_notMem hq.2]
              omega
            simpa only [he] using ih hk')
      simpa only [Nat.cast_succ, add_mul, one_mul, add_comm] using hs

theorem grow_card {V : Type} {ask : Fresh V} {v : V} {A k : ℕ}
    {S U : Finset V} {n : ℕ}
    (h : (some U, n) ∈ (grow ask v A k S).support) : U.card ≤ A := by
  classical
  induction k generalizing S n with
  | zero => simp [grow, Paid.ret] at h
  | succ k ih =>
    simp only [grow] at h
    split at h
    · simp [Paid.ret] at h
    · rename_i hc
      obtain ⟨a, ha, hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      obtain ⟨b, hb, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
      cases a with
      | mk q charge =>
        cases q with
        | none =>
          simp only at hb
          have hb' : b = (some S, 0) := by simpa [Paid.ret] using hb
          subst b
          simp only [Prod.mk.injEq, Option.some.injEq] at he
          rw [← he.1]
          exact Nat.le_of_not_gt hc
        | some u =>
          cases b with
          | mk r cost =>
            simp only [Prod.mk.injEq] at he
            rw [he.1] at hb
            exact ih hb

end PathPrinting.Balls
