module

public import PathPrinting.BandSearch
public import PathPrinting.BatchBalance

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Balls Paid
open scoped GraphFlow

variable {V : Type} [Fintype V]

theorem Tuned.subheight {G D : SimpleGraph V} {x y a b : V} {c : V → ℕ}
    {L K g : ℕ} {P : Balls.Settings} {i : Fin (P.clocks+1)} {T γ : ℝ}
    (h : Tuned G x y c L P i T) (hd : D ≤ G)
    (p : D.Walk x y) (hp : p.length = D.dist x y) (hin : Inside G x L p)
    (hres : Locality.Resists p γ) (hK : 2^K ≤ L)
    (hcap : 2*p.length ≤ (2:ℕ)^K) (he : 5*P.θ < 1/24)
    (hg : γ = (1/2:ℝ)^g) (hroom : 64*(p.length:ℝ)/γ ≤ L)
    (q : D.Walk a b) (hq : q.IsSubwalk p) (hpos : 0 < q.length) :
    Paid.Meets (searchHeight P c i D K g a b)
      (fun H => q.length ≤ H ∧ (H:ℝ) ≤ 16*q.length/γ ∧ 4*H ≤ L)
      (((K:ℝ)+1)*T) (((K:ℝ)+1)*P.η) := by
  classical
  obtain ⟨R, hr, hl⟩ := hres q hq hpos
  have hpath := Walk.isPath_of_isSubwalk hq (p.isPath_of_length_eq_dist hp)
  have hab : a ≠ b := by
    intro heq
    subst b
    exact hpos.ne' (Walk.isPath_iff_nil.mp hpath).length_eq_zero
  obtain ⟨N, hN⟩ := exists_orientation D
  obtain ⟨F, hF, hFle⟩ := exists_electric_le_path D N hN q hpath
  have hupper : R ≤ (q.length : ℝ) :=
    ((electric_resistance N hN hab hF).2.2 _ hr.2.1).trans hFle
  obtain ⟨j, k, hjk, hk, _, _, hlen⟩ := subwalk_indices p q hq
  have hqp : q.length ≤ p.length := by omega
  have hqp' : (q.length : ℝ) ≤ p.length := by exact_mod_cast hqp
  have hpos' : (1:ℝ) ≤ q.length := by exact_mod_cast hpos
  have hcap' : (2:ℝ)*(p.length:ℝ) ≤ (2:ℝ)^K := by exact_mod_cast hcap
  have hR : 2*max 1 R ≤ (2:ℝ)^K := by
    have : max 1 R ≤ (p.length:ℝ) := max_le (hpos'.trans hqp') (hupper.trans hqp')
    nlinarith
  have ha : ClockReuse.Ball G x a L := hin.sub hq a (by simp)
  have hb : ClockReuse.Ball G x b L := hin.sub hq b (by simp)
  have hγ : 0 < γ := by rw [hg]; positivity
  have hh := h.height hd ha hb hK he hr hR hpos' hg hl hupper
  apply hh.weaken ?_ le_rfl le_rfl
  intro H hH
  refine ⟨by exact_mod_cast hH.1, hH.2, ?_⟩
  have hdv : (q.length:ℝ)/γ ≤ (p.length:ℝ)/γ :=
    div_le_div_of_nonneg_right hqp' hγ.le
  have hbound : (4*H:ℝ) ≤ L := by
    simp only [div_eq_mul_inv] at hH hroom hdv
    nlinarith
  exact_mod_cast hbound

end PathPrinting.Electrical
