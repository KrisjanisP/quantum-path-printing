module

public import PathPrinting.BallMajorant
public import PathPrinting.BallPlans

@[expose] public section
noncomputable section
namespace PathPrinting.Balls

theorem above_le {x : ℝ} {k : ℕ} (h : x ≤ (2:ℝ)^k) :
    above x ≤ k+1 := by
  unfold above
  apply Nat.add_le_add_right
  apply Nat.clog_le_of_le_pow
  exact Nat.ceil_le.mpr (by exact_mod_cast h)

theorem Base.clock_bound {X : Base} {P : Settings} {b N : ℕ} {α M δ : ℝ}
    (h : P.Planned b α N M δ) (hm : M ≤ 4*(N:ℝ)^2)
    (hn : X.Cost (Nat.clog 2 (N+1)) 1) (ht : X.Cost P.θ⁻¹ 32)
    (hr : X.Cost (P.radius b α) 9) :
    X.Cost P.levels 4 ∧ X.Cost P.bits 40 ∧ X.Cost P.clocks 48 := by
  let L := Nat.clog 2 (N+1)
  have hpow : (N:ℝ)+1 ≤ (2:ℝ)^L := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (N+1)
  have hl : P.levels ≤ 2+L+1 := by
    rw [h.levels]
    apply above_le
    rw [pow_add]
    norm_num
    linarith
  have hLc : X.Cost (L:ℝ) 1 := hn
  have hlevel : X.Cost P.levels 4 := by
    have hc := (X.const (x := 3) (by norm_num) (by norm_num)).add hLc
    apply (hc.raise (by norm_num : max 1 1 + 1 ≤ 4)).mono (by positivity)
    have : P.levels ≤ 3+L := by omega
    exact_mod_cast this
  have habove (x : ℝ) : above x ≤ ⌈x⌉₊+1 := by
    unfold above
    apply Nat.add_le_add_right
    apply Nat.clog_le_of_le_pow
    exact Nat.lt_two_pow_self.le
  have hb : P.bits ≤ ⌈16*P.θ⁻¹⌉₊+1 := by
    rw [h.precision, div_eq_mul_inv]
    exact habove _
  have h16 : X.Cost (16:ℝ) 1 := X.const (by norm_num) (by norm_num)
  have hb' := ((h16.mul ht).ceil.add X.unit)
  have hbits : X.Cost P.bits 40 := by
    apply (hb'.raise (by norm_num : max (1+32+1) 0 + 1 ≤ 40)).mono (by positivity)
    exact_mod_cast hb
  let A : ℝ := 16 * P.radius b α * P.θ⁻¹
  have hA : X.Cost A 42 := by
    dsimp [A]
    exact (h16.mul hr).mul ht
  have harg : 4*P.radius b α/P.θ * ((N:ℝ)*M) ≤ A*((N:ℝ)+1)^3 := by
    have hn0 : (0:ℝ) ≤ N := by positivity
    have hr0 := hr.nonneg
    have ht0 := ht.nonneg
    have hn3 : (N:ℝ)^3 ≤ ((N:ℝ)+1)^3 :=
      pow_le_pow_left₀ hn0 (by linarith) 3
    have hh := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ 4*P.radius b α*P.θ⁻¹*(N:ℝ) by positivity)
    have hh2 := mul_le_mul_of_nonneg_left hn3
      (show 0 ≤ 16*P.radius b α*P.θ⁻¹ by positivity)
    dsimp [A]
    rw [div_eq_mul_inv]
    nlinarith
  have hargpow : 4*P.radius b α/P.θ * ((N:ℝ)*M) ≤
      (2:ℝ)^(⌈A⌉₊ + 3*L) := by
    calc
      _ ≤ A*((N:ℝ)+1)^3 := harg
      _ ≤ (2:ℝ)^⌈A⌉₊ * ((2:ℝ)^L)^3 := by
        apply mul_le_mul
        · exact (Nat.le_ceil A).trans (by exact_mod_cast (Nat.lt_two_pow_self (n := ⌈A⌉₊)).le)
        · exact pow_le_pow_left₀ (by positivity) hpow 3
        · positivity
        · positivity
      _ = _ := by rw [pow_add, Nat.mul_comm 3 L, pow_mul]
  have hk : P.clocks ≤ ⌈A⌉₊ + 3*L + 1 := by
    rw [h.clocks]
    exact above_le hargpow
  have h3 : X.Cost (3:ℝ) 1 := X.const (by norm_num) (by norm_num)
  have hkcost := ((hA.ceil.add (h3.mul hLc)).add X.unit)
  have hclock : X.Cost P.clocks 48 := by
    apply (hkcost.raise (by norm_num : max (max (42+1) (1+1)+1) 0 + 1 ≤ 48)).mono
      (by positivity)
    exact_mod_cast hk
  exact ⟨hlevel, hbits, hclock⟩

end PathPrinting.Balls
