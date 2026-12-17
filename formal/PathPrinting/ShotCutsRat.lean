module

public import PathPrinting.ShotGate
public import PathPrinting.LightBudget

@[expose] public section
namespace PathPrinting.Electrical.Board

/-- First count failing the rational balance test, or `m+1` if all pass. -/
def balanceRat (m : ℕ) (ρ : ℚ) : Cut m :=
  ⟨if 2*ρ ≤ 0 then m+1 else if 1 < 2*ρ then 0
    else min (m+1) (⌊(m : ℚ)/(1+2*ρ)⌋₊+1), by
    split
    · omega
    · split
      · omega
      · exact (min_le_left _ _).trans_lt (by omega)⟩

/-- First count passing the rational rejection test, with `m+1` as sentinel. -/
def rejectRat (m : ℕ) (r : ℚ) : Cut m :=
  ⟨if m = 0 then (if 1-r/2 ≤ 0 then 0 else 1)
    else min ⌈(1-r/2) * (m : ℚ)⌉₊ (m+1), by
    split
    · split <;> omega
    · exact (min_le_right _ _).trans_lt (by omega)⟩

def keepRat (m : ℕ) (q : ℚ) : ℕ :=
  ⌈q * (m : ℚ)⌉₊

theorem ceilRat_cast (x : ℚ) : ⌈x⌉₊ = ⌈(x : ℝ)⌉₊ := by
  apply le_antisymm <;> rw [Nat.ceil_le]
  · exact_mod_cast (Nat.le_ceil (x : ℝ))
  · exact_mod_cast (Nat.le_ceil x)

theorem rejectRat_eq (m : ℕ) (r : ℚ) : rejectRat m r = rejectCut m (r : ℝ) := by
  have hr : (1-r/2 ≤ 0) ↔ (1-(r : ℝ)/2 ≤ 0) := by exact_mod_cast Iff.rfl
  have hc : ⌈(1-r/2) * (m : ℚ)⌉₊ = ⌈(1-(r : ℝ)/2) * (m : ℝ)⌉₊ := by
    rw [ceilRat_cast]
    push_cast
    rfl
  apply Fin.ext
  simp only [rejectRat, rejectCut, hr, hc]

theorem keepRat_eq (m : ℕ) (q : ℚ) : keepRat m q = ⌈(q : ℝ)*m⌉₊ := by
  rw [keepRat, ceilRat_cast]
  push_cast
  rfl

private theorem balance_test {m : ℕ} (a : Fin (m+1)) {t : ℝ} (ht : 0 ≤ t) :
    t ≤ decodeR 1 ((a.val : ℝ)/m) ↔ t ≤ 1 ∧ (a.val : ℝ) ≤ m/(1+t) := by
  have ha : a.val ≤ m := Nat.le_of_lt_succ a.isLt
  have hx : (a.val : ℝ)/m ≤ 1 := by
    by_cases hm : m = 0
    · simp [hm]
    · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))).mpr (Nat.cast_le.mpr ha)
  have hp : (0 : ℝ) < max (1/2) ((a.val : ℝ)/m) :=
    (by norm_num : (0 : ℝ) < 1/2).trans_le (le_max_left _ _)
  have ht' : 0 < 1+t := by positivity
  have hhalf : ((1 : ℝ)/2 ≤ 1/(1+t)) ↔ t ≤ 1 := by
    rw [le_div_iff₀ ht']
    constructor <;> intro h <;> linarith
  have hcount : ((a.val : ℝ)/m ≤ 1/(1+t)) ↔ (a.val : ℝ) ≤ m/(1+t) := by
    by_cases hm : m = 0
    · have hz : a.val = 0 := by omega
      simp [hm, hz, ht'.le]
    · have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      rw [div_le_div_iff₀ hm' ht', one_mul, le_div_iff₀ ht']
  rw [decodeR, min_eq_right (max_le (by norm_num) hx), one_mul, le_sub_iff_add_le,
    add_comm t 1, le_div_iff₀ hp, mul_comm, ← le_div_iff₀ ht', max_le_iff, hhalf, hcount]

private theorem balanceRat_lt_iff {m : ℕ} (ρ : ℚ) (a : Fin (m+1)) :
    a.val < (balanceRat m ρ).val ↔ 2*(ρ : ℝ) ≤ decodeR 1 ((a.val : ℝ)/m) := by
  by_cases h0 : 2*ρ ≤ 0
  · have h0' : 2*(ρ : ℝ) ≤ 0 := by exact_mod_cast h0
    have hz : (0 : ℝ) ≤ decodeR 1 ((a.val : ℝ)/m) :=
      (balance_test a le_rfl).2 ⟨by norm_num, by simpa using
        (Nat.cast_le.mpr (Nat.le_of_lt_succ a.isLt) : (a.val : ℝ) ≤ m)⟩
    simp [balanceRat, h0, a.isLt, h0'.trans hz]
  · have h0' : 0 ≤ 2*(ρ : ℝ) := by exact_mod_cast (le_of_not_ge h0)
    rw [balance_test a h0']
    by_cases h1 : 1 < 2*ρ
    · have h1' : (1 : ℝ) < 2*(ρ : ℝ) := by exact_mod_cast h1
      simp [balanceRat, h0, h1, h1'.not_ge]
    · have h1' : 2*(ρ : ℝ) ≤ 1 := by exact_mod_cast (le_of_not_gt h1)
      have hden : 0 < (1 : ℚ)+2*ρ :=
        zero_lt_one.trans_le (le_add_of_nonneg_right (le_of_not_ge h0))
      simp only [balanceRat, ite_eq_right h0, ite_eq_right h1, lt_min_iff, a.isLt, true_and,
        h1', Nat.lt_succ_iff]
      rw [Nat.le_floor_iff (div_nonneg (Nat.cast_nonneg m) hden.le)]
      exact_mod_cast Iff.rfl

theorem balanceRat_eq (m : ℕ) (ρ : ℚ) : balanceRat m ρ = balanceCut m (ρ : ℝ) := by
  have h (a : Fin (m+1)) :
      a.val < (balanceRat m ρ).val ↔ a.val < (balanceCut m (ρ : ℝ)).val := by
    rw [balanceRat_lt_iff]
    simpa only [both, div_one, min_self, and_self, decide_eq_decide] using
      (both_eq (ρ : ℝ) a a (H := 1) (by norm_num)).symm
  apply Fin.ext
  by_contra! hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ha : (balanceRat m ρ).val < m+1 := by
      have := (balanceCut m (ρ : ℝ)).isLt
      omega
    exact (Nat.lt_irrefl _) ((h ⟨_, ha⟩).2 hlt)
  · have ha : (balanceCut m (ρ : ℝ)).val < m+1 := by
      have := (balanceRat m ρ).isLt
      omega
    exact (Nat.lt_irrefl _) ((h ⟨_, ha⟩).1 hgt)

end PathPrinting.Electrical.Board
