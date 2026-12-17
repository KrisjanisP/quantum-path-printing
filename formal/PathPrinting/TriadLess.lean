module

public import PathPrinting.TriadAccess

@[expose] public section
namespace PathPrinting.Blocks.Triad

open Thin

def joinName {h : ℕ} (a : ℕ) (v : Addr h × Addr h) : Addr (h+h) :=
  Fin.ofNat (2^(h+h)) (2^a*v.1.val+v.2.val%2^a)

theorem join_bit {h : ℕ} (a : ℕ) (v : Addr h × Addr h) (i : Fin (h+h)) :
    (joinName a v).val.testBit i.val =
      if i.val < a then v.2.val.testBit i.val else v.1.val.testBit (i.val-a) := by
  change ((2^a*v.1.val+v.2.val%2^a) % 2^(h+h)).testBit i.val = _
  rw [Nat.testBit_mod_two_pow]
  simp only [i.isLt, decide_true, Bool.true_and]
  rw [Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos a))]
  by_cases hi : i.val < a <;> simp [hi, Nat.testBit_mod_two_pow]

def boundary (a q : ℕ) := q/2^(a+a)

def lastName (a q : ℕ) := q%2^(a+a)

private theorem block_lt {t x s c r : ℕ} (hx : x < s) (hr : r < s) :
    t*s+x < c*s+r ↔ t < c ∨ (t < c+1 ∧ x < r) := by
  rcases lt_trichotomy t c with ht | rfl | ht
  · have hs : t*s+s ≤ c*s := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)
    omega
  · omega
  · have hs : c*s+s ≤ t*s := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)
    omega

theorem deck_lt {n h a m l : ℕ} {Ω : Type} (b : Ω → Sym2 (Fin n) → Bool)
    (z : Fin l → Ω) (hl : l < 2^m) (ha : a ≤ h) (hn : n ≤ 2^a)
    (hn' : n ≤ 2^h) (u : Sym2 (Fin n)) (q : ℕ) :
    (deck b m a z).key u < q ↔ birth b z u < boundary a q ∨
      (birth b z u < boundary a q + 1 ∧
        (joinName a (edgeName hn' u)).val < lastName a q) := by
  let p := Forest.sortedEnds u
  have hx : p.1.val < 2^a := p.1.isLt.trans_le hn
  have hy : p.2.val < 2^a := p.2.isLt.trans_le hn
  have hlo : p.1.val * 2^a + p.2.val < 2^(a+a) := by
    rw [Nat.pow_add]
    calc
      p.1.val * 2^a + p.2.val < p.1.val * 2^a + 2^a := Nat.add_lt_add_left hy _
      _ = p.1.val.succ * 2^a := (Nat.succ_mul _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hx)
  have hpow : 2^(a+a) ≤ 2^(h+h) :=
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add ha ha)
  have hname : (joinName a (edgeName hn' u)).val = p.1.val * 2^a + p.2.val := by
    change (2^a * p.1.val + p.2.val % 2^a) % 2^(h+h) = _
    rw [Nat.mod_eq_of_lt hy, Nat.mul_comm (2^a), Nat.mod_eq_of_lt (hlo.trans_le hpow)]
  have hkey : (deck b m a z).key u =
      birth b z u * 2^(a+a) + (p.1.val * 2^a + p.2.val) := by
    simp only [deck, Kruskal.code, Fin.val_ofNat,
      Nat.mod_eq_of_lt ((birth_le b z u).trans_lt hl)]
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
  have hq : boundary a q * 2^(a+a) + lastName a q = q := by
    rw [boundary, lastName, Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  rw [hkey, hname]
  have hc := block_lt (t := birth b z u) (c := boundary a q) hlo
    (show lastName a q < 2^(a+a) from Nat.mod_lt _ (Nat.two_pow_pos _))
  rwa [hq] at hc

end PathPrinting.Blocks.Triad
