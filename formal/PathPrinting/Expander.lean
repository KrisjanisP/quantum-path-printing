module

public import PathPrinting.Reflection

@[expose] public section
noncomputable section
namespace PathPrinting.Expander
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Mixes (T : H →ₗ[ℝ] H) (u : H) (ρ : ℝ) : Prop :=
  T u = u ∧ (∀ x, ⟪u,T x⟫ = ⟪u,x⟫) ∧
  ∀ x, ⟪u,x⟫ = 0 → ‖T x‖ ≤ ρ * ‖x‖

private lemma residual_orth (u z : H) (hu : ‖u‖ = 1) :
    ⟪u, z - ⟪u,z⟫ • u⟫ = 0 := by
  simp [inner_sub_right, real_inner_smul_right, hu]

private lemma residual_norm (u z : H) (hu : ‖u‖ = 1) :
    ‖z - ⟪u,z⟫ • u‖^2 + ⟪u,z⟫^2 = ‖z‖^2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
  simp only [real_inner_smul_right, real_inner_comm z u]
  ring

private lemma fixed_inner_bound (P : Reflection.Projector H) (u z : H) (hz : P.map z = z) :
    |⟪u,z⟫| ≤ ‖P.map u‖ * ‖z‖ := by
  have h := abs_real_inner_le_norm (P.map u) z
  rw [P.symmetric, hz] at h
  exact h

private lemma weighted_bound (P : Reflection.Projector H) (u z : H) (ρ : ℝ)
    (hu : ‖u‖ = 1) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hz : P.map z = z) :
    ⟪u,z⟫^2 + ρ * ‖z - ⟪u,z⟫ • u‖^2 ≤
      (‖P.map u‖^2 + (1 - ‖P.map u‖^2)*ρ) * ‖z‖^2 := by
  have hh := fixed_inner_bound P u z hz
  have hs : ⟪u,z⟫^2 ≤ ‖P.map u‖^2 * ‖z‖^2 := by
    have hh2 := pow_le_pow_left₀ (abs_nonneg ⟪u,z⟫) hh 2
    nlinarith [sq_abs ⟪u,z⟫, sq_nonneg (‖P.map u‖ * ‖z‖)]
  have he := residual_norm u z hu
  have hm := mul_nonneg (sub_nonneg.mpr hρ1) (sub_nonneg.mpr hs)
  nlinarith

theorem compressed_norm (P : Reflection.Projector H) (u : H) (T : H →ₗ[ℝ] H) (ρ : ℝ)
    (hu : ‖u‖ = 1) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hT : Mixes T u ρ)
    (x : H) (hx : P.map x = x) :
    ‖P.map (T x)‖ ≤ (‖P.map u‖^2 + (1 - ‖P.map u‖^2)*ρ) * ‖x‖ := by
  let y := P.map (T x)
  let a := ⟪u,x⟫
  let b := ⟪u,y⟫
  let r := x - a • u
  let s := y - b • u
  let c := ‖r‖
  let d := ‖s‖
  let q := ‖P.map u‖^2 + (1 - ‖P.map u‖^2)*ρ
  have hy : P.map y = y := P.idem (T x)
  have hr : ⟪u,r⟫ = 0 := residual_orth u x hu
  have hs : ⟪u,s⟫ = 0 := residual_orth u y hu
  have hxnorm : c^2 + a^2 = ‖x‖^2 := residual_norm u x hu
  have hynorm : d^2 + b^2 = ‖y‖^2 := residual_norm u y hu
  have hmix : ‖T r‖ ≤ ρ*c := hT.2.2 r hr
  have hyTx : ‖y‖^2 = ⟪y,T x⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← P.symmetric, hy]
  have hdec : ⟪y,T x⟫ = b*a + ⟪s,T r⟫ := by
    have ex : x = a • u + r := by dsimp [r]; module
    have ey : y = b • u + s := by dsimp [s]; module
    conv_lhs => rw [ex, ey]
    simp only [map_add, map_smul, hT.1, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one]
    have hz : ⟪u,T r⟫ = 0 := by rw [hT.2.1, hr]
    rw [hz]
    have hs' : ⟪s,u⟫ = 0 := by rw [real_inner_comm, hs]
    rw [hs']
    ring
  have hc : 0 ≤ c := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have ha : 0 ≤ |a| := abs_nonneg _
  have hb : 0 ≤ |b| := abs_nonneg _
  have he : ‖y‖^2 ≤ |a| * |b| + ρ*d*c := by
    have hi := real_inner_le_norm s (T r)
    have hp := mul_le_mul_of_nonneg_left hmix hd
    have hab := le_abs_self (a*b)
    rw [abs_mul] at hab
    rw [hyTx, hdec]
    nlinarith
  have hfacx : a^2 + ρ*c^2 ≤ q * ‖x‖^2 := weighted_bound P u x ρ hu hρ hρ1 hx
  have hfacy : b^2 + ρ*d^2 ≤ q * ‖y‖^2 := weighted_bound P u y ρ hu hρ hρ1 hy
  have hq : 0 ≤ q := by
    have hp : ‖P.map u‖^2 ≤ 1 := by
      have hh := abs_real_inner_le_norm u (P.map u)
      rw [hu, one_mul] at hh
      have heq : ⟪u,P.map u⟫ = ‖P.map u‖^2 := by
        rw [← real_inner_self_eq_norm_sq, Reflection.projector_inner]
      rw [heq, abs_of_nonneg (sq_nonneg _)] at hh
      nlinarith [sq_nonneg (‖P.map u‖ - 1), norm_nonneg (P.map u)]
    dsimp [q]; positivity
  have hcauchy : (|a| * |b| + ρ*d*c)^2 ≤ (a^2+ρ*c^2)*(b^2+ρ*d^2) := by
    have hh := mul_nonneg hρ (sq_nonneg (|a| * d - |b| * c))
    rw [← sq_abs a, ← sq_abs b]
    nlinarith only [hh]
  have hprod := mul_le_mul hfacx hfacy (by positivity : 0 ≤ b^2 + ρ*d^2)
    (mul_nonneg hq (sq_nonneg ‖x‖))
  have hn := norm_nonneg y
  have htarget : ‖y‖ ≤ q * ‖x‖ := by
    have hl : 0 ≤ |a| * |b| + ρ*d*c := by positivity
    have hr' : 0 ≤ q * ‖x‖ := mul_nonneg hq (norm_nonneg x)
    have hsq1 := pow_le_pow_left₀ (sq_nonneg ‖y‖) he 2
    have hsq : (‖y‖^2)^2 ≤ (q*‖x‖)^2 * ‖y‖^2 := by
      calc
        _ ≤ (|a| * |b| + ρ*d*c)^2 := hsq1
        _ ≤ (a^2+ρ*c^2)*(b^2+ρ*d^2) := hcauchy
        _ ≤ (q*‖x‖^2)*(q*‖y‖^2) := hprod
        _ = (q*‖x‖)^2 * ‖y‖^2 := by ring
    by_cases hz : ‖y‖ = 0
    · simpa [hz] using hr'
    · have hpos : 0 < ‖y‖^2 := sq_pos_of_pos (lt_of_le_of_ne hn (Ne.symm hz))
      have hh : ‖y‖^2 ≤ (q*‖x‖)^2 := by
        have : (‖y‖^2) * (‖y‖^2) ≤ (q*‖x‖)^2 * ‖y‖^2 := by nlinarith only [hsq]
        exact le_of_mul_le_mul_right this hpos
      exact (sq_le_sq₀ hn hr').mp hh
  exact htarget

lemma Mixes.pow {T : H →ₗ[ℝ] H} {u : H} {ρ : ℝ}
    (hT : Mixes T u ρ) (hρ : 0 ≤ ρ) (n : ℕ) : Mixes (T^n) u (ρ^n) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> simp
  | succ n ih =>
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ', mul_apply_eq_comp, ih.1, hT.1]
    · intro x
      rw [pow_succ', mul_apply_eq_comp, hT.2.1, ih.2.1]
    · intro x hx
      rw [pow_succ', mul_apply_eq_comp, pow_succ']
      have ho : ⟪u,(T^n) x⟫ = 0 := by rw [ih.2.1, hx]
      calc
        ‖T ((T^n) x)‖ ≤ ρ * ‖(T^n) x‖ := hT.2.2 _ ho
        _ ≤ ρ * (ρ^n * ‖x‖) := mul_le_mul_of_nonneg_left (ih.2.2 x hx) hρ
        _ = _ := by ring

def run (P : Reflection.Projector H) (u : H) : List (H →ₗ[ℝ] H) → H
  | [] => P.map u
  | T :: ts => P.map (T (run P u ts))

theorem bad_sequence (P : Reflection.Projector H) (u : H) (ρ : ℝ)
    (hu : ‖u‖ = 1) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (ts : List (H →ₗ[ℝ] H)) (hmix : ∀ T ∈ ts, Mixes T u ρ) :
    |⟪u,run P u ts⟫| ≤ ‖P.map u‖^2 *
      (‖P.map u‖^2 + (1-‖P.map u‖^2)*ρ)^ts.length := by
  let q := ‖P.map u‖^2 + (1-‖P.map u‖^2)*ρ
  have hq : 0 ≤ q := by
    dsimp [q]
    have hh := mul_nonneg (sub_nonneg.mpr hρ1) (sq_nonneg ‖P.map u‖)
    nlinarith
  have fixed (ss : List (H →ₗ[ℝ] H)) : P.map (run P u ss) = run P u ss := by
    cases ss <;> simp [run, P.idem]
  have norm_run : ∀ ss : List (H →ₗ[ℝ] H), (∀ T ∈ ss, Mixes T u ρ) →
      ‖run P u ss‖ ≤ q^ss.length * ‖P.map u‖ := by
    intro ss
    induction ss with
    | nil => intro _; simp [run]
    | cons T ts ih =>
      intro hm
      have ht : Mixes T u ρ := hm T (by simp)
      have hi := ih (fun U hU => hm U (by simp [hU]))
      have hc := compressed_norm P u T ρ hu hρ hρ1 ht (run P u ts) (fixed ts)
      change ‖P.map (T (run P u ts))‖ ≤ q^(ts.length+1) * ‖P.map u‖
      calc
        _ ≤ q * ‖run P u ts‖ := hc
        _ ≤ q * (q^ts.length * ‖P.map u‖) := mul_le_mul_of_nonneg_left hi hq
        _ = _ := by rw [pow_succ]; ring
  have hi := fixed_inner_bound P u (run P u ts) (fixed ts)
  have hn := norm_run ts hmix
  calc
    _ ≤ ‖P.map u‖ * ‖run P u ts‖ := hi
    _ ≤ ‖P.map u‖ * (q^ts.length * ‖P.map u‖) :=
      mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ = _ := by dsimp [q]; ring

end PathPrinting.Expander
