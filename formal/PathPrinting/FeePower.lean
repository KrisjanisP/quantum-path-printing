module

public import PathPrinting.RunCost

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

variable {V : Type} {G : SimpleGraph V} (Q : CutPlan G)

theorem load_power (L M : ℕ) (hn : 1 ≤ Q.N) (hm : Q.m+1 ≤ 5*Q.N)
    (hl : Q.L ≤ Q.N^2) (ht : L ≤ 4000001*Q.N^2)
    (hw : Nat.log 2 (Nat.log 2 M) ≤ 3*Q.N) :
    Q.loadFactor L M ≤ (1000000000000:ℝ) * (Q.N:ℝ)^58 := by
  let n : ℝ := Q.N
  have hn' : 1 ≤ n := by dsimp [n]; exact_mod_cast hn
  have hm' : ((Q.m+1:ℕ):ℝ) ≤ 5*n := by dsimp [n]; exact_mod_cast hm
  have hl' : (Q.L:ℝ) ≤ n^2 := by dsimp [n]; exact_mod_cast hl
  have ht' : (L:ℝ) ≤ 4000001*n^2 := by dsimp [n]; exact_mod_cast ht
  have hw' : (Nat.log 2 (Nat.log 2 M):ℝ) ≤ 3*n := by dsimp [n]; exact_mod_cast hw
  have hp (a b : ℕ) (h : a ≤ b) : n^a ≤ n^b := pow_le_pow_right₀ hn' h
  have nn : 0 ≤ n := by linarith
  have hL : 0 ≤ (Q.L:ℝ) := Nat.cast_nonneg _
  have hf : 1 + (Q.L:ℝ)*n^16 ≤ 2*n^18 := by
    have hmul : (Q.L:ℝ)*n^16 ≤ n^2*n^16 := mul_le_mul_of_nonneg_right hl' (pow_nonneg nn _)
    have h1 := hp 0 18 (by omega)
    simp only [pow_zero] at h1
    nlinarith [show n^2*n^16 = n^18 by ring]
  have hs : (Q.scanLimit:ℝ) ≤ 3*n^18 := by
    have hmul : (Q.L:ℝ)*n^16 ≤ n^2*n^16 := mul_le_mul_of_nonneg_right hl' (pow_nonneg nn _)
    have h2 := hp 2 18 (by omega)
    simp only [scanLimit, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    nlinarith [show n^2*n^16 = n^18 by ring]
  have ha : 1 + ((Q.m+1:ℕ):ℝ)*(2+(Nat.log 2 (Nat.log 2 M):ℝ)) ≤ 26*n^2 := by
    have hmul : ((Q.m+1:ℕ):ℝ)*(2+(Nat.log 2 (Nat.log 2 M):ℝ)) ≤ (5*n)*(2+3*n) := by
      gcongr
    nlinarith [sq_nonneg (n-1)]
  have hd : (Q.loadBound M:ℝ) ≤ 52*n^20 := by
    have hmul := mul_le_mul ha hf (by positivity) (by positivity : 0 ≤ 26*n^2)
    simp only [loadBound, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one,
      Nat.cast_ofNat] at hmul ⊢
    nlinarith [show n^2*n^18 = n^20 by ring]
  have hd0 : 0 ≤ (Q.loadBound M:ℝ) := Nat.cast_nonneg _
  have hb : 1+(Q.loadBound M:ℝ)+(Q.loadBound M:ℝ)^2 ≤ 3000*n^40 := by
    have hsq : (Q.loadBound M:ℝ)^2 ≤ (52*n^20)^2 := by gcongr
    have h1 := hp 0 40 (by omega)
    have h20 := hp 20 40 (by omega)
    simp only [pow_zero] at h1
    nlinarith [show (n^20)^2 = n^40 by ring]
  have hfee : Q.feeFactor L ≤ 13000000*n^18 := by
    have h2 := hp 2 18 (by omega)
    have h1 := hp 0 18 (by omega)
    simp only [pow_zero] at h1
    unfold feeFactor
    push_cast
    nlinarith
  unfold loadFactor
  have hprod := mul_le_mul hb (show 3*Q.feeFactor L ≤ 3*(13000000*n^18) by linarith)
    (mul_nonneg (by norm_num) (Q.feeFactor_nonneg L)) (by positivity : 0 ≤ 3000*n^40)
  nlinarith [show n^40*n^18 = n^58 by ring]

end PathPrinting.Forest.CutPlan
