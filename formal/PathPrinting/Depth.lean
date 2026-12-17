module

public import PathPrinting.Scheme

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}

theorem scheme_depth (p : G.Walk s t) (hp : p.IsPath) (T a : ℕ)
    (hu : T ≤ 8*p.length) (hn : a+17 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    let Q := scheme p T a
    (Q.m+1)*baseLog n ≤ 6*Nat.clog 2 n ∧ Q.m+1 ≤ 5*Q.N ∧
      Q.L ≤ Q.N^2 ∧ 17 ≤ Q.N := by
  let n := Fintype.card V
  let j := baseLog n
  let b := startLog n a T
  let ℓ := Nat.clog 2 n
  change a+17 ≤ ℓ at hn
  obtain ⟨hj, hmin, hmax⟩ := baseLog_spec n (by omega)
  change 0 < j at hj
  change ℓ ≤ 2^j at hmin
  change 2^j ≤ n at hmax
  have hb : b ≤ 4*ℓ :=
    start_bound n T (listSize n a) (by omega)
      (hu.trans (Nat.mul_le_mul_left _ hp.length_lt.le)) (listSize_le n a hn)
  have hjl : j ≤ ℓ := by
    have h := Nat.clog_mono_right 2 hmax
    have he : Nat.clog 2 (2^j) = j := by simp
    omega
  have hm : (b+j-1)/j ≤ b := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hj).2
    have hbj : b ≤ b*j := by
      simpa using Nat.mul_le_mul_left b hj
    rw [Nat.succ_mul]
    omega
  have hdiv := Nat.div_mul_le_self (b+j-1) j
  have hL := listSize_le n a hn
  change ((b+j-1)/j+1)*j ≤ 6*ℓ ∧ (b+j-1)/j+1 ≤ 5*2^j ∧
    listSize n a ≤ (2^j)^2 ∧ 17 ≤ 2^j
  refine ⟨?_, ?_, ?_, by omega⟩
  · rw [Nat.add_mul, Nat.one_mul]
    omega
  · omega
  · exact hL.trans (Nat.pow_le_pow_left hmin 2)

theorem scheme_start (p : G.Walk s t) (T a : ℕ) (hT : 0 < T) :
    let Q := scheme p T a
    ∀ i, Q.h i ≤ 32*Q.L*T := by
  dsimp only
  intro i
  let n := Fintype.card V
  let b := startLog n a T
  have hb : 2^b ≤ 2*(16*listSize n a*T) := by
    by_cases h : b = 0
    · have hL : 0 < listSize n a := by
        unfold listSize SeedWalk.count
        omega
      simp only [h, pow_zero]
      nlinarith
    · have hp : 2^(b-1) < 16*listSize n a*T := by
        apply Nat.pow_lt_of_lt_clog
        change b-1 < b
        omega
      have he : b = (b-1)+1 := by omega
      rw [he, pow_succ]
      omega
  change scale b (baseLog n) i ≤ 32*listSize n a*T
  exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans (by nlinarith)

end PathPrinting.Forest
