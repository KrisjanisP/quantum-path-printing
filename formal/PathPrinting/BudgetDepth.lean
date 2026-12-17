module

public import PathPrinting.CutPartial
public import PathPrinting.Decay

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Prefix
open SimpleGraph GraphFlow

variable {V : Type} [Fintype V] {D : SimpleGraph V} {x y : V}
  {p : D.Walk x y} {R : Rules} {μ η : ℝ} {t : Prefix V}

theorem Valid.width (h : t.Valid η R D x y) (hp : Witness p μ)
    (hm : 0 < μ) (hm' : μ ≤ 1) (hr : margin R.q R.γ ≤ 1)
    (k : ℕ) (v : Visit V) (hv : v ∈ t.layer k D x y) :
    0 < v.width ∧ (v.width : ℝ) ≤ (1-margin R.q R.γ)^k*p.length := by
  induction t generalizing D x y k with
  | stop b =>
    cases k with
    | zero =>
      cases b with
      | false => simp [layer, marked] at hv
      | true =>
        simp [layer, marked] at hv
        subst v
        exact ⟨(h rfl).1, by simp [Visit.width, hp.1]⟩
    | succ k => simp [layer] at hv
  | branch b u w l r il ir =>
    obtain ⟨hb,hs,hl,hrr⟩ := h
    cases k with
    | zero =>
      cases b with
      | false => simp [layer, marked] at hv
      | true =>
        simp [layer, marked] at hv
        subst v
        exact ⟨(hb rfl).1, by simp [Visit.width, hp.1]⟩
    | succ k =>
      have ho : (p.mapLe (le_refl D)).length = D.dist x y := by simpa using hp.1
      obtain ⟨adj,a,c,_,ha,hc,hlen,hal,hcl,_⟩ := hs.children hp hm hm' le_rfl ho
        ⟨.nil,.nil,by simp⟩
      simp only [layer, List.mem_append] at hv
      have hpow : 0 ≤ (1-margin R.q R.γ)^k := pow_nonneg (by linarith) _
      rcases hv with hv | hv
      · obtain ⟨hvpos,hvle⟩ := il hl ha k hv
        refine ⟨hvpos, hvle.trans ?_⟩
        calc
          (1-margin R.q R.γ)^k * (a.length:ℝ) ≤
              (1-margin R.q R.γ)^k * ((1-margin R.q R.γ)*p.length) :=
                mul_le_mul_of_nonneg_left hal hpow
          _ = (1-margin R.q R.γ)^(k+1)*p.length := by rw [pow_succ]; ring
      · obtain ⟨hvpos,hvle⟩ := ir hrr hc k hv
        refine ⟨hvpos, hvle.trans ?_⟩
        calc
          (1-margin R.q R.γ)^k * (c.length:ℝ) ≤
              (1-margin R.q R.γ)^k * ((1-margin R.q R.γ)*p.length) :=
                mul_le_mul_of_nonneg_left hcl hpow
          _ = (1-margin R.q R.γ)^(k+1)*p.length := by rw [pow_succ]; ring

def levels (R : Rules) (n : ℕ) : ℕ :=
  ⌈1 / margin R.q R.γ⌉₊ * Nat.clog 2 (n+1)

theorem repeats_le_levels (R : Rules) (n : ℕ) (hρ : 0 < margin R.q R.γ) :
    Confidence.repeats (margin R.q R.γ) (1/((n:ℝ)+1)) ≤ levels R n := by
  have hp : n+1 ≤ 2 ^ Nat.clog 2 (n+1) := Nat.le_pow_clog (by decide) _
  have hp' : (n:ℝ)+1 ≤ (2:ℝ) ^ Nat.clog 2 (n+1) := by exact_mod_cast hp
  have hl₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl : Real.log ((n:ℝ)+1) ≤ Nat.clog 2 (n+1) := by
    calc
      _ ≤ Real.log ((2:ℝ) ^ Nat.clog 2 (n+1)) :=
        Real.log_le_log (by positivity) hp'
      _ = (Nat.clog 2 (n+1):ℝ) * Real.log 2 := Real.log_pow _ _
      _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) hl₂
  unfold Confidence.repeats levels
  rw [one_div, Real.log_inv, neg_neg]
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul, mul_comm (↑⌈1 / margin R.q R.γ⌉₊ : ℝ), div_eq_mul_inv, ← one_div]
  exact mul_le_mul hl (Nat.le_ceil _) (div_nonneg zero_le_one hρ.le) (Nat.cast_nonneg _)

theorem Valid.empty (h : t.Valid η R D x y) (hp : Witness p μ)
    (hm : 0 < μ) (hm' : μ ≤ 1) (hr : margin R.q R.γ ≤ 1)
    (hr' : 0 < margin R.q R.γ) {n k : ℕ} (hn : p.length ≤ n)
    (hk : levels R n ≤ k) : t.layer k D x y = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  obtain ⟨hvpos,hvle⟩ := h.width hp hm hm' hr k v hv
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hd : (1-margin R.q R.γ)^k ≤ 1/((n:ℝ)+1) :=
    Confidence.decay hr' hr (by positivity) ((repeats_le_levels R n hr').trans hk)
  have hp0 : (0:ℝ) ≤ p.length := Nat.cast_nonneg _
  have hpn : (p.length:ℝ) ≤ n := by exact_mod_cast hn
  have hvone : (1:ℝ) ≤ v.width := by exact_mod_cast hvpos
  have hbound := mul_le_mul_of_nonneg_right hd hp0
  have hlt : 1/((n:ℝ)+1) * (p.length:ℝ) < 1 := by
    have : (p.length:ℝ) < (n:ℝ)+1 := by linarith
    rw [one_div, inv_mul_lt_iff₀ (by positivity)]
    linarith
  linarith

end PathPrinting.Electrical.Prefix
