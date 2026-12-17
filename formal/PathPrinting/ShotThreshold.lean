module

public import PathPrinting.BandEstimate

@[expose] public section
namespace PathPrinting.Electrical.Board

/-- Compare ratios by cross-multiplying their integer numerators and denominators.
A zero slope uses its own second component, and a negative slope is rejected. -/
def accepts {ι : Type} (f : ι → ℚ × ℚ) (k : Option ι) (i : ι) : Bool :=
  let (b, a) := f i
  if 0 < b.num then
    match k with
    | none => false
    | some j =>
      let (d, c) := f j
      decide (0 < d.num ∧
        (c.num * ↑d.den) * (↑a.den * b.num) ≤ (a.num * ↑b.den) * (↑c.den * d.num))
  else decide (b.num = 0 ∧ 0 ≤ a.num)

private theorem ratio_le_iff (a b c d : ℚ) (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔
      (a.num * ↑b.den) * (↑c.den * d.num) ≤ (c.num * ↑d.den) * (↑a.den * b.num) := by
  rw [Rat.div_def', Rat.div_def']
  exact Rat.divInt_le_divInt
    (mul_pos (by exact_mod_cast a.den_pos) (Rat.num_pos.mpr hb))
    (mul_pos (by exact_mod_cast c.den_pos) (Rat.num_pos.mpr hd))

/-- Store an index of least ratio among the passing positive slopes, if any. -/
noncomputable def preset {ι : Type} [Fintype ι] (f : ι → ℚ × ℚ) (c : ℝ) :
    Option ι := by
  classical
  let ratio (i : ι) := (f i).2 / (f i).1
  let passing := Finset.univ.filter (fun i => 0 < (f i).1 ∧ c ≤ (ratio i : ℝ))
  exact if h : passing.Nonempty then
    some (Finset.exists_min_image passing ratio h).choose
  else none

theorem accepts_iff {ι : Type} [Fintype ι] (f : ι → ℚ × ℚ) (c : ℝ) (i : ι)
    (hi : 0 ≤ (f i).1) :
    accepts f (preset f c) i = true ↔ c * ((f i).1 : ℝ) ≤ ((f i).2 : ℝ) := by
  by_cases hz : (f i).1 = 0
  · simp [accepts, Rat.num_nonneg, hz]
  have hp : 0 < (f i).1 := lt_of_le_of_ne hi (fun he => hz he.symm)
  have hratio : c ≤ (((f i).2 / (f i).1 : ℚ) : ℝ) ↔
      c * ((f i).1 : ℝ) ≤ ((f i).2 : ℝ) := by
    rw [Rat.cast_div, le_div_iff₀ (Rat.cast_pos.mpr hp)]
  rw [← hratio]
  unfold preset
  dsimp only
  split
  · rename_i h
    have hmin := (Finset.exists_min_image _ (fun j => (f j).2 / (f j).1) h).choose_spec
    have hj := (Finset.mem_filter.mp hmin.1).2
    simp only [accepts, Rat.num_pos, hp, hj.1, ite_true, decide_eq_true_eq, true_and]
    rw [← ratio_le_iff _ _ _ _ hj.1 hp]
    exact ⟨fun hle => hj.2.trans (Rat.cast_le.mpr hle),
      fun hle => hmin.2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hle⟩)⟩
  · rename_i h
    simp only [accepts, Rat.num_pos, hp, ite_true, Bool.false_eq_true, false_iff]
    exact fun hle => h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hle⟩⟩

/-- With a rational threshold the original inequality is directly computable. -/
def acceptsRat {ι : Type} (f : ι → ℚ × ℚ) (c : ℚ) (i : ι) : Bool :=
  let (a, b) := f i
  decide (c.num * a.num * ↑b.den ≤ b.num * (↑c.den * ↑a.den))

theorem cross_iff (a b c : ℚ) :
    a * b ≤ c ↔ a.num * b.num * ↑c.den ≤ c.num * (↑a.den * ↑b.den) := by
  conv_lhs =>
    rw [← a.num_divInt_den, ← b.num_divInt_den, ← c.num_divInt_den, Rat.divInt_mul_divInt]
  exact Rat.divInt_le_divInt
    (mul_pos (by exact_mod_cast a.den_pos) (by exact_mod_cast b.den_pos))
    (by exact_mod_cast c.den_pos)

theorem accepts_eq_acceptsRat {ι : Type} [Fintype ι] (f : ι → ℚ × ℚ) (c : ℚ)
    (i : ι) (hi : 0 ≤ (f i).1) :
    accepts f (preset f (c : ℝ)) i = acceptsRat f c i := by
  apply Bool.eq_iff_iff.mpr
  rw [accepts_iff f (c : ℝ) i hi, ← Rat.cast_mul, Rat.cast_le]
  simpa only [acceptsRat, decide_eq_true_eq] using cross_iff c (f i).1 (f i).2

end PathPrinting.Electrical.Board
