module

public import PathPrinting.EndScheduled

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial

variable {V : Type} [Fintype V]

theorem height_exponent (C : Dial V) (D : SimpleGraph V) (s : V × V) {H : ℕ}
    (h : H ∈ (C.height D s).support) : ∃ q : ℕ, H = 2^q ∧ q ≤ 2+C.K+C.g := by
  classical
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  unfold searchHeight Paid.send at hz
  obtain ⟨w, _, hw⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  subst z
  simp only
  refine ⟨_,rfl,?_⟩
  have := firstIndex_le C.K (fun j => decide ((1/2:ℝ) ≤
    if hj : j < C.K+1 then w.1 ⟨j,hj⟩ else 0))
  omega

theorem height_support (C : Dial V) (D : SimpleGraph V) (s : V × V) {H : ℕ}
    (h : H ∈ (C.height D s).support) : 1 ≤ H ∧ 4*H ≤ 2^(4+C.K+C.g) := by
  obtain ⟨q,rfl,hq⟩ := C.height_exponent D s h
  constructor
  · exact Nat.one_le_pow _ _ (by omega)
  · rw [show 4 = (2:ℕ)^2 by norm_num, ← pow_add]
    apply Nat.pow_le_pow_right (by omega)
    omega

theorem exponent_scale (k g : ℕ) :
    2^(4+(k+1)+g : ℕ) ≤ 2^(10+k+g) := by
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem real_scale (d k g : ℕ) (hd : d ≤ 2^k) :
    64*(d:ℝ)/((1/2:ℝ)^g) ≤ ((2^(10+k+g):ℕ):ℝ) := by
  have hd' : (d:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hd
  have hp : (0:ℝ) < (1/2:ℝ)^g := by positivity
  apply (div_le_iff₀ hp).2
  push_cast
  rw [pow_add, pow_add]
  have hcancel : (2:ℝ)^g * (1/2:ℝ)^g = 1 := by
    rw [← mul_pow]
    norm_num
  have heq : (2:ℝ)^10 * (2:ℝ)^k * (2:ℝ)^g * (1/2:ℝ)^g =
      1024 * (2:ℝ)^k := by rw [mul_assoc ((2:ℝ)^10 * 2^k), hcancel]; norm_num
  rw [heq]
  nlinarith

end PathPrinting.Electrical.Dial
