module

public import PathPrinting.AccessWire
public import PathPrinting.WireCost

@[expose] public section
namespace PathPrinting.Physical

theorem bay_card (d r l : ℕ) :
    Fintype.card (Bay d r l) = 2^(2*d + r*(l+1)) := by
  change Fintype.card ((Word d × Word d) × Replies r l) = _
  rw [Fintype.card_prod, Fintype.card_prod, replies_card]
  simp only [Word, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← pow_add, ← pow_add]
  congr 1
  omega

theorem bay_width {A : Type} [Fintype A] {u b k d r l : ℕ}
    (hu : 20 ≤ u) (hb : b ≤ 33*u) (hk : k ≤ 32*u)
    (hd : d ≤ 27*u) (ha : Fintype.card A ≤ 2^(2*u)) :
    Fintype.card (Bool × A × Ripple.Address b k (Bay d r l)) ≤
      2^(187*u + r*(l+1)) := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_prod,
    Ripple.address_card, bay_card]
  apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ ha)).trans
  have heq : 2 * (2^(2*u) * (2^(Ripple.bits b k) * 2^(2*d + r*(l+1)))) =
      2^(1 + 2*u + Ripple.bits b k + (2*d + r*(l+1))) := by
    simp only [pow_add, pow_one]
    ac_rfl
  rw [heq]
  exact Nat.pow_le_pow_right (by decide) (by unfold Ripple.bits; omega)

theorem request_width {V : Type} [Fintype V] {u p : ℕ}
    (hn : Fintype.card V ≤ 2^u) (hp : p ≤ u) :
    Fintype.card (Request V p) ≤ 2^(2*u) := by
  simp only [Request, Fintype.card_prod, Fintype.card_fin]
  apply (Nat.mul_le_mul_right _ hn).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem matrix_width {V : Type} [Fintype V] {u : ℕ}
    (hn : Fintype.card V ≤ 2^u) :
    Fintype.card (V × V) ≤ 2^(2*u) := by
  rw [Fintype.card_prod]
  apply (Nat.mul_le_mul hn hn).trans
  rw [← pow_add]
  rw [show u + u = 2*u by omega]

end PathPrinting.Physical
