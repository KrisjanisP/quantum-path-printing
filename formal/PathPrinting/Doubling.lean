module

public import PathPrinting.Decisions

@[expose] public section

noncomputable section

namespace PathPrinting.Forest

noncomputable def crossing {K : ℕ} (e : Fin (K+1) → ℝ) : Fin (K+1) := by
  classical
  if h : ∃ i : ℕ, ∃ hi : i ≤ K, 1/2 ≤ e ⟨i, Nat.lt_succ_of_le hi⟩ then
    exact ⟨Nat.find h, Nat.lt_succ_of_le (Nat.find_spec h).1⟩
  else
    exact ⟨K, Nat.lt_succ_self K⟩

theorem crossing_spec {K : ℕ} (e : Fin (K+1) → ℝ) (R : ℝ)
    (hR : 1 ≤ R) (hK : 2*R ≤ (2:ℝ)^K)
    (he : ∀ i, |e i - (2:ℝ)^i.val / ((2:ℝ)^i.val + R)| < 1/24) :
    1/2 ≤ e (crossing e) ∧ (∀ j < crossing e, e j < 1/2) ∧
      R/2 ≤ (2:ℝ)^(crossing e).val ∧ (2:ℝ)^(crossing e).val ≤ 4*R := by
  classical
  have hR0 : 0 ≤ R := by linarith
  have hkpos : 0 < (2:ℝ)^K + R := by positivity
  have hkfrac : 2/3 ≤ (2:ℝ)^K / ((2:ℝ)^K + R) := by
    apply (le_div_iff₀ hkpos).2
    linarith
  have hkobs : 1/2 ≤ e ⟨K, Nat.lt_succ_self K⟩ := by
    have hh := (abs_lt.mp (he ⟨K, Nat.lt_succ_self K⟩)).1
    linarith
  have hex : ∃ i : ℕ, ∃ hi : i ≤ K, 1/2 ≤ e ⟨i, Nat.lt_succ_of_le hi⟩ :=
    ⟨K, le_refl _, hkobs⟩
  let E (i : ℕ) : ℝ := if hi : i ≤ K then e ⟨i, Nat.lt_succ_of_le hi⟩
    else (2:ℝ)^i / ((2:ℝ)^i + R)
  have heE : ∀ i, |E i - (2:ℝ)^i / ((2:ℝ)^i + R)| < 1/24 := by
    intro i
    by_cases hi : i ≤ K
    · simpa [E, hi] using he ⟨i, Nat.lt_succ_of_le hi⟩
    · simp [E, hi]
  obtain ⟨i, hi, hprev, hlow, hupp⟩ := Decisions.first_crossing R E hR0 heE
  have hiK : i ≤ K := by
    by_contra hn
    have hkprev := hprev K (by omega)
    have heq : E K = e ⟨K, Nat.lt_succ_self K⟩ := by simp [E]
    rw [heq] at hkprev
    linarith
  have hival : 1/2 ≤ e ⟨i, Nat.lt_succ_of_le hiK⟩ := by simpa [E, hiK] using hi
  have hfind_le : Nat.find hex ≤ i := Nat.find_min' hex ⟨hiK, hival⟩
  have hi_le : i ≤ Nat.find hex := by
    by_contra hn
    have hj := hprev (Nat.find hex) (by omega)
    obtain ⟨hfbound, hf⟩ := Nat.find_spec hex
    have heq : E (Nat.find hex) = e ⟨Nat.find hex, Nat.lt_succ_of_le hfbound⟩ := by
      simp only [E, dite_eq_left hfbound]
    rw [heq] at hj
    linarith
  have hidx : (crossing e).val = i := by
    have heq : Nat.find hex = i := by omega
    unfold crossing
    rw [dite_eq_left hex]
    exact heq
  have hc : crossing e = ⟨i, Nat.lt_succ_of_le hiK⟩ := Fin.ext hidx
  constructor
  · simpa [hc] using hival
  constructor
  · intro j hj
    have hjk : j.val ≤ K := Nat.le_of_lt_succ j.isLt
    have hji : j.val < i := by
      change j.val < (crossing e).val at hj
      omega
    have hh := hprev j.val hji
    simpa [E, hjk] using hh
  · rw [hidx]
    exact ⟨(le_max_right 1 (R/2)).trans hlow, by simpa [max_eq_right hR] using hupp⟩

end PathPrinting.Forest
