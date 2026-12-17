module

public import PathPrinting.NameOrder

@[expose] public section

namespace PathPrinting.Blocks.Kruskal

variable {n r d : ℕ}

/-- The hash, then the sorted endpoint labels in two `d`-bit fields. -/
def code (d : ℕ) (hash : Sym2 (Fin n) → Fin (2 ^ r)) (e : Sym2 (Fin n)) : ℕ :=
  let p := Forest.sortedEnds e
  ((hash e).val * 2 ^ d + p.1.val) * 2 ^ d + p.2.val

/-- Read the two endpoint fields, reducing out-of-range labels modulo `n`. -/
def unpack (n d : ℕ) [NeZero n] (m : ℕ) : Fin n × Fin n :=
  (Fin.ofNat n (m / 2 ^ d % 2 ^ d), Fin.ofNat n (m % 2 ^ d))

theorem code_prefix (hn : n ≤ 2 ^ d) (hash : Sym2 (Fin n) → Fin (2 ^ r))
    (e : Sym2 (Fin n)) (k : ℕ) :
    code d hash e < k * 2 ^ d * 2 ^ d ↔ (hash e).val < k := by
  let b := 2 ^ d
  let h := (hash e).val
  let p := Forest.sortedEnds e
  have hu : p.1.val < b := p.1.isLt.trans_le hn
  have hv : p.2.val < b := p.2.isLt.trans_le hn
  change (h * b + p.1.val) * b + p.2.val < k * b * b ↔ h < k
  constructor
  · intro hm
    apply Nat.lt_of_not_ge
    intro hkh
    have ha : k * b ≤ h * b + p.1.val :=
      (Nat.mul_le_mul_right b hkh).trans (Nat.le_add_right _ _)
    have hb : k * b * b ≤ (h * b + p.1.val) * b + p.2.val :=
      (Nat.mul_le_mul_right b ha).trans (Nat.le_add_right _ _)
    exact (Nat.not_lt_of_ge hb) hm
  · intro hhk
    have ha : h * b + p.1.val < k * b := calc
      h * b + p.1.val < h * b + b := Nat.add_lt_add_left hu _
      _ = h.succ * b := (Nat.succ_mul _ _).symm
      _ ≤ k * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hhk)
    calc
      (h * b + p.1.val) * b + p.2.val < (h * b + p.1.val) * b + b :=
        Nat.add_lt_add_left hv _
      _ = (h * b + p.1.val).succ * b := (Nat.succ_mul _ _).symm
      _ ≤ k * b * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt ha)

theorem code_bound (hn : n ≤ 2 ^ d) (hash : Sym2 (Fin n) → Fin (2 ^ r))
    (e : Sym2 (Fin n)) : code d hash e < 2 ^ (r + d + d) := by
  rw [Nat.pow_add, Nat.pow_add]
  exact (code_prefix hn hash e (2 ^ r)).2 (hash e).isLt

theorem unpack_code [NeZero n] (hn : n ≤ 2 ^ d) (hash : Sym2 (Fin n) → Fin (2 ^ r))
    (e : Sym2 (Fin n)) : unpack n d (code d hash e) = Forest.sortedEnds e := by
  let b := 2 ^ d
  let h := (hash e).val
  let p := Forest.sortedEnds e
  have hb : 0 < b := Nat.pow_pos Nat.two_pos
  have hu : p.1.val < b := p.1.isLt.trans_le hn
  have hv : p.2.val < b := p.2.isLt.trans_le hn
  have hd : ((h * b + p.1.val) * b + p.2.val) / b = h * b + p.1.val := by
    rw [Nat.mul_comm (h * b + p.1.val) b, Nat.mul_add_div hb, Nat.div_eq_of_lt hv,
      Nat.add_zero]
  have hmod (x y : ℕ) (hy : y < b) : (x * b + y) % b = y := by
    rw [Nat.mul_comm x b, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  change (Fin.ofNat n (((h * b + p.1.val) * b + p.2.val) / b % b),
    Fin.ofNat n (((h * b + p.1.val) * b + p.2.val) % b)) = p
  rw [hd, hmod _ _ hu, hmod _ _ hv]
  exact Prod.ext (Fin.ext (Nat.mod_eq_of_lt p.1.isLt))
    (Fin.ext (Nat.mod_eq_of_lt p.2.isLt))

end PathPrinting.Blocks.Kruskal
