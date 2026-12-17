module

public import PathPrinting.BandEstimate

@[expose] public section
namespace PathPrinting.Electrical.Board

/-- The sentinel `m+1` is one past every possible count. -/
abbrev Cut (m : ℕ) := Fin (m+2)

def above {m : ℕ} (k : Cut m) (a : Fin (m+1)) : Bool :=
  decide (k.val ≤ a.val)

noncomputable def rejectCut (m : ℕ) (r : ℝ) : Cut m :=
  ⟨if m = 0 then (if 1-r/2 ≤ 0 then 0 else 1)
    else min ⌈(1-r/2) * (m : ℝ)⌉₊ (m+1), by
    split
    · split <;> omega
    · exact (min_le_right _ _).trans_lt (by omega)⟩

theorem above_eq {m : ℕ} (r : ℝ) (a : Fin (m+1)) :
    above (rejectCut m r) a = decide (1-r/2 ≤ (a.val : ℝ)/m) := by
  apply decide_eq_decide.mpr
  by_cases hm : m = 0
  · subst m
    have ha : a.val = 0 := by omega
    simp only [rejectCut, ha, Nat.cast_zero, div_zero]
    by_cases hr : 1-r/2 ≤ 0 <;> simp [hr]
  · have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    simp only [rejectCut, ite_eq_right hm, min_le_iff]
    rw [or_iff_left (by omega), Nat.ceil_le, le_div_iff₀ hm']

def both {m : ℕ} (k : Cut m) (a b : Fin (m+1)) : Bool :=
  decide (a.val < k.val ∧ b.val < k.val)

private theorem balanceAntitone (m : ℕ) :
    Antitone (fun j : ℕ => decodeR 1 ((j : ℝ)/m)) := by
  intro i j hij
  have hr : (i : ℝ)/m ≤ (j : ℝ)/m :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg m)
  have hc := min_le_min_left 1 (max_le_max_left (1/2) hr)
  have hp : (0 : ℝ) < min 1 (max (1/2) ((i : ℝ)/m)) :=
    lt_min (by norm_num) ((by norm_num : (0 : ℝ) < 1/2).trans_le (le_max_left _ _))
  simpa only [decodeR, one_mul] using sub_le_sub_right (one_div_le_one_div_of_le hp hc) 1

private theorem balanceExists (m : ℕ) (ρ : ℝ) :
    ∃ j : ℕ, j = m+1 ∨ decodeR 1 ((j : ℝ)/m) < 2*ρ :=
  ⟨m+1, Or.inl rfl⟩

/-- The first failing count, or the sentinel if all counts pass. -/
noncomputable def balanceCut (m : ℕ) (ρ : ℝ) : Cut m := by
  have hex : ∃ j : ℕ, j = m+1 ∨ decodeR 1 ((j : ℝ)/m) < 2*ρ :=
    ⟨m+1, Or.inl rfl⟩
  exact ⟨Nat.find hex, Nat.lt_succ_of_le (Nat.find_min' hex (Or.inl rfl))⟩

private theorem balance_lt_iff {m : ℕ} (ρ : ℝ) (a : Fin (m+1)) :
    a.val < (balanceCut m ρ).val ↔ 2*ρ ≤ decodeR 1 ((a.val : ℝ)/m) := by
  change a.val < Nat.find (balanceExists m ρ) ↔ _
  constructor
  · intro ha
    exact le_of_not_gt (fun hf => Nat.find_min (balanceExists m ρ) ha (Or.inr hf))
  · intro ha
    by_contra! h
    rcases Nat.find_spec (balanceExists m ρ) with hs | hf
    · omega
    · exact hf.not_ge (ha.trans (balanceAntitone m h))

theorem both_eq {m : ℕ} (ρ : ℝ) (a b : Fin (m+1)) {H : ℝ} (hH : 0 < H) :
    both (balanceCut m ρ) a b = decide
      (2*ρ ≤ min (decodeR H ((a.val : ℝ)/m) / H) (decodeR H ((b.val : ℝ)/m) / H)) := by
  have hscale (x : ℝ) : decodeR H x / H = decodeR 1 x := by
    simp only [decodeR, one_mul, mul_div_cancel_left₀ _ hH.ne']
  apply decide_eq_decide.mpr
  simp only [le_min_iff, hscale, balance_lt_iff]

end PathPrinting.Electrical.Board
