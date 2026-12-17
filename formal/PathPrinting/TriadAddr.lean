module

public import PathPrinting.TriadGates
public import PathPrinting.BitFields
public import PathPrinting.MaskEdge

@[expose] public section
namespace PathPrinting.Blocks.Triad

/-- Pack the low `h` bits of each field, with `i` first and `x` last. -/
def address (h : ℕ) (x y i : ℕ) : Addr (3*h) :=
  Fin.ofNat (2^(3*h)) (2^h * (2^h * x + y % 2^h) + i % 2^h)

theorem address_bit (h : ℕ) (x y i : ℕ) (j : Fin (3*h)) :
    (address h x y i).val.testBit j.val =
      if j.val < h then i.testBit j.val
      else if j.val < 2*h then y.testBit (j.val-h) else x.testBit (j.val-2*h) := by
  change ((2^h * (2^h * x + y % 2^h) + i % 2^h) % 2^(3*h)).testBit j.val = _
  rw [Nat.testBit_mod_two_pow]
  simp only [j.isLt, decide_true, Bool.true_and]
  rw [Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos h))]
  by_cases hj : j.val < h
  · simp [hj]
  · simp only [ite_eq_right hj]
    have hmid : j.val-h < h ↔ j.val < 2*h := by omega
    have hhigh : j.val-h-h = j.val-2*h := by omega
    rw [Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos h)), hhigh]
    by_cases hj₂ : j.val < 2*h
    · simp [hj₂, hmid.mpr hj₂]
    · simp [hj₂, mt hmid.mp hj₂]

def slot (n d h : ℕ) (u : Sym2 (Fin n) × Fin d) : ℕ :=
  (address h (Forest.sortedEnds u.1).1.val (Forest.sortedEnds u.1).2.val u.2.val).val

theorem slot_inj {n d h : ℕ} (hn : n ≤ 2^h) (hd : d ≤ 2^h) :
    Function.Injective (slot n d h) := by
  intro u v huv
  have same (j : Fin (3*h)) := congrArg (fun z : ℕ => z.testBit j.val) huv
  simp only [slot, address_bit] at same
  have eqField {a b : ℕ} (ha : a < 2^h) (hb : b < 2^h)
      (hab : ∀ j < h, a.testBit j = b.testBit j) : a = b := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < h
    · exact hab j hj
    · have hp : 2^h ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (ha.trans_le hp), Nat.testBit_lt_two_pow (hb.trans_le hp)]
  have hx : (Forest.sortedEnds u.1).1 = (Forest.sortedEnds v.1).1 := by
    apply Fin.ext
    refine eqField ((Forest.sortedEnds u.1).1.isLt.trans_le hn)
      ((Forest.sortedEnds v.1).1.isLt.trans_le hn) ?_
    intro j hj
    have hj₁ : ¬ 2*h+j < h := by omega
    have hj₂ : ¬ 2*h+j < 2*h := by omega
    have hj₃ : 2*h+j-2*h = j := by omega
    simpa only [ite_eq_right hj₁, ite_eq_right hj₂, hj₃] using same ⟨2*h+j, by omega⟩
  have hy : (Forest.sortedEnds u.1).2 = (Forest.sortedEnds v.1).2 := by
    apply Fin.ext
    refine eqField ((Forest.sortedEnds u.1).2.isLt.trans_le hn)
      ((Forest.sortedEnds v.1).2.isLt.trans_le hn) ?_
    intro j hj
    have hj₁ : ¬ h+j < h := by omega
    have hj₂ : h+j < 2*h := by omega
    have hj₃ : h+j-h = j := by omega
    simpa only [ite_eq_right hj₁, ite_eq_left hj₂, hj₃] using same ⟨h+j, by omega⟩
  have hi : u.2 = v.2 := by
    apply Fin.ext
    refine eqField (u.2.isLt.trans_le hd) (v.2.isLt.trans_le hd) ?_
    intro j hj
    simpa only [ite_eq_left hj] using same ⟨j, by omega⟩
  have hs : Forest.sortedEnds u.1 = Forest.sortedEnds v.1 := Prod.ext hx hy
  refine Prod.ext ?_ hi
  rw [← Forest.namedEnds_sorted, ← Forest.namedEnds_sorted] at hs
  exact (Forest.namedEnds_spec _).symm.trans (by rw [hs, Forest.namedEnds_spec])

end PathPrinting.Blocks.Triad
