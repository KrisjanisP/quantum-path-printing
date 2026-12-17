module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic

@[expose] public section

namespace PathPrinting.Locality

theorem packing {ι : Type*} (s : Finset ι) (a b : ι → ℕ) (n A k : ℕ)
    (hpos : ∀ i ∈ s, a i < b i) (hbound : ∀ i ∈ s, b i ≤ n)
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i ≤ a j ∨ b j ≤ a i)
    (hclose : ∀ i ∈ s, a i < k + A * (b i - a i) ∧ k < a i + A * (b i - a i)) :
    s.card ≤ (Nat.log 2 n + 1) * (4*A+1) := by
  classical
  let l : ι → ℕ := fun i => Nat.log 2 (b i - a i)
  let w : ι → ℕ := fun i => 2 ^ l i
  have hw (i : ι) : 0 < w i := by simp [w]
  have hlen (i : ι) (hi : i ∈ s) : w i ≤ b i - a i ∧ b i - a i < 2 * w i := by
    constructor
    · exact Nat.pow_log_le_self 2 (by have := hpos i hi; omega)
    · have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (b i - a i)
      simpa [w, l, pow_succ, Nat.mul_comm] using h
  have hnear (i : ι) (hi : i ∈ s) :
      a i / w i ≤ k / w i + 2*A ∧ k / w i ≤ a i / w i + 2*A := by
    have hl := hlen i hi
    have hc := hclose i hi
    have ha := Nat.div_mul_le_self (a i) (w i)
    have hk := Nat.div_mul_le_self k (w i)
    have ha' : a i < (a i / w i + 1) * w i := (Nat.div_lt_iff_lt_mul (hw i)).mp (by omega)
    have hk' : k < (k / w i + 1) * w i := (Nat.div_lt_iff_lt_mul (hw i)).mp (by omega)
    have hm := Nat.mul_lt_mul_of_pos_left hl.2 (show 0 < A + 1 by omega)
    have hm' := Nat.mul_le_mul_left A (Nat.le_of_lt hl.2)
    constructor <;> nlinarith
  let f : ι → ℕ × ℕ := fun i => (l i, a i / w i + 2*A - k / w i)
  have hc : s.card ≤ ((Finset.range (Nat.log 2 n + 1)).product (Finset.range (4*A+1))).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      have hn := hnear i hi
      have hlog : l i ≤ Nat.log 2 n := Nat.log_mono_right (by have := hbound i hi; omega)
      change f i ∈ (Finset.range (Nat.log 2 n + 1)).product (Finset.range (4*A+1))
      dsimp [f]
      rw [Finset.mem_product]
      simp only [Finset.mem_range]
      constructor <;> omega
    · intro i hi j hj he
      have hscale : l i = l j := congrArg Prod.fst he
      have hw_eq : w i = w j := by simp [w, hscale]
      have hn_i := hnear i hi
      have hn_j := hnear j hj
      have hv := congrArg Prod.snd he
      dsimp [f] at hv
      rw [← hw_eq] at hv hn_j
      have hq : a i / w i = a j / w i := by omega
      by_contra hij
      have hd := hdis i hi j hj hij
      have hiw := (hlen i hi).1
      have hjw := (hlen j hj).1
      rw [← hw_eq] at hjw
      have hia := Nat.div_mul_le_self (a i) (w i)
      have hja := Nat.div_mul_le_self (a j) (w i)
      have hia' : a i < (a i / w i + 1) * w i := (Nat.div_lt_iff_lt_mul (hw i)).mp (by omega)
      have hja' : a j < (a j / w i + 1) * w i := (Nat.div_lt_iff_lt_mul (hw i)).mp (by omega)
      have hpi := hpos i hi
      have hpj := hpos j hj
      have hiw' : a i + w i ≤ b i := by omega
      have hjw' : a j + w i ≤ b j := by omega
      rw [hq] at hia hia'
      rcases hd with hd | hd <;> nlinarith
  simpa using hc

end PathPrinting.Locality
