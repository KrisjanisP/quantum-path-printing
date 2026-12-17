module

public import PathPrinting.InspectOrder

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open SimpleGraph PathEnergy
open scoped BigOperators

def ramp (R i k : ℕ) : ℝ := max 0 (1 - |(k:ℝ) - i|/R)

theorem ramp_center (R i : ℕ) : ramp R i i = 1 := by
  simp [ramp]

theorem ramp_range (R i k : ℕ) : ramp R i k ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  exact sub_le_self _ (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))

theorem ramp_near {R i k : ℕ} (hR : 0 < R) (h : ramp R i k ≠ 0) :
    k < i+R ∧ i < k+R := by
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  have hp : 0 < ramp R i k := lt_of_le_of_ne (ramp_range R i k).1 h.symm
  rcases lt_max_iff.mp hp with h0 | h1
  · exact (lt_irrefl _ h0).elim
  have hd : |(k:ℝ) - i| < R := by
    simpa using (div_lt_iff₀ hr).mp (sub_pos.mp h1)
  obtain ⟨hl, hu⟩ := abs_lt.mp hd
  have hk : (k : ℝ) < (i : ℝ) + R := by linarith
  have hi : (i : ℝ) < (k : ℝ) + R := by linarith
  exact ⟨by exact_mod_cast hk, by exact_mod_cast hi⟩

private theorem ramp_step {R : ℕ} (i k : ℕ) :
    |ramp R i k - ramp R i (k+1)| ≤ 1/(R:ℝ) := by
  have hs : ((k:ℝ) - i) - ((↑(k+1):ℝ) - i) = -1 := by
    push_cast
    ring
  have hd := abs_abs_sub_abs_le_abs_sub ((↑(k+1):ℝ) - i) ((k:ℝ) - i)
  rw [abs_sub_comm ((↑(k+1):ℝ) - i) ((k:ℝ) - i), hs, abs_neg, abs_one] at hd
  have hr : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  calc
    |ramp R i k - ramp R i (k+1)| ≤
        |(1 - |(k:ℝ) - i|/R) - (1 - |(↑(k+1):ℝ) - i|/R)| := by
      simp only [ramp, max_comm (0:ℝ)]
      exact abs_max_sub_max_le_abs (1 - |(k:ℝ) - i|/R) (1 - |(↑(k+1):ℝ) - i|/R) 0
    _ = abs (|(↑(k+1):ℝ) - i| - |(k:ℝ) - i|)/R := by
      conv_rhs => rw [← abs_of_nonneg hr, ← abs_div, sub_div]
      congr 1
      ring
    _ ≤ 1/(R:ℝ) := div_le_div_of_nonneg_right hd hr

theorem ramp_energy {V : Type} {T : SimpleGraph V} {a b : V} (p : T.Walk a b)
    {R i : ℕ} (hR : 0 < R) (f : V → ℝ)
    (hf : ∀ k ≤ p.length, f (p.getVert k) = ramp R i k) :
    (p.edges.map (dropSq f)).sum ≤ 2/(R:ℝ) := by
  let d (k : ℕ) := (ramp R i k - ramp R i (k+1))^2
  have hsum : (p.edges.map (dropSq f)).sum = ∑ k ∈ Finset.range p.edges.length, d k := by
    rw [← Fin.sum_univ_fun_getElem, Finset.sum_range]
    apply Finset.sum_congr rfl
    intro k _
    have hk : (k : ℕ) < p.length := p.length_edges ▸ k.isLt
    rw [Walk.getElem_edges, dropSq_mk, hf _ hk.le, hf _ (Nat.succ_le_of_lt hk)]
  let I := Finset.Ico (i-R) (i+R)
  let S := Finset.range p.edges.length
  have hout (k : ℕ) (hk : k ∉ I) : d k = 0 := by
    have h₀ : ramp R i k = 0 := by
      by_contra hn
      obtain ⟨hu, hl⟩ := ramp_near hR hn
      exact hk (Finset.mem_Ico.mpr ⟨by omega, hu⟩)
    have h₁ : ramp R i (k+1) = 0 := by
      by_contra hn
      obtain ⟨hu, hl⟩ := ramp_near hR hn
      exact hk (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    simp [d, h₀, h₁]
  have hcard : I.card ≤ 2*R := by
    dsimp [I]
    rw [Nat.card_Ico]
    omega
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  have hcard' : (I.card : ℝ) ≤ 2*(R:ℝ) := by exact_mod_cast hcard
  calc
    (p.edges.map (dropSq f)).sum = ∑ k ∈ S, d k := hsum
    _ = ∑ k ∈ S ∩ I, d k := by
      symm
      exact Finset.sum_subset Finset.inter_subset_left
        (fun k hk hki => hout k (fun hi => hki (Finset.mem_inter.mpr ⟨hk, hi⟩)))
    _ ≤ ∑ k ∈ I, d k :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun k _ _ => sq_nonneg _)
    _ ≤ ∑ _k ∈ I, (1/(R:ℝ))^2 := by
      apply Finset.sum_le_sum
      intro k _
      exact sq_le_sq.mpr ((ramp_step i k).trans_eq (abs_of_nonneg (one_div_nonneg.mpr hr.le)).symm)
    _ = (I.card : ℝ) * (1/(R:ℝ))^2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2*(R:ℝ)) * (1/(R:ℝ))^2 := mul_le_mul_of_nonneg_right hcard' (sq_nonneg _)
    _ = 2/(R:ℝ) := by field_simp

end PathPrinting.Blocks.Inspection
