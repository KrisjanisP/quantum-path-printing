module

public import PathPrinting.ArborGuarded

@[expose] public section
namespace PathPrinting.Physical.Halo

abbrev Room (u p q : ℕ) := Fin (2^u) × Bool × Fin (2^(p+q))

/-- Split a word into its raw vertex, branch bit and full slot. -/
def room (u p q : ℕ) : Word (u+1+(p+q)) ≃ Room u p q where
  toFun x :=
    let z := Ingress.fields u p q x
    (z.vertex,z.aux,z.slot)
  invFun z := SeedWalk.joinDigits (u+1) (p+q)
    (SeedWalk.joinDigits u 1 ((indexBits u).symm z.1, SeedWalk.singleDigit z.2.1),
      (indexBits (p+q)).symm z.2.2)
  left_inv x := by
    let parts := (SeedWalk.joinDigits (u+1) (p+q)).symm x
    let taps := (SeedWalk.joinDigits u 1).symm parts.1
    change SeedWalk.joinDigits (u+1) (p+q)
      (SeedWalk.joinDigits u 1
        ((indexBits u).symm (indexBits u taps.1), SeedWalk.singleDigit (taps.2 0)),
        (indexBits (p+q)).symm (indexBits (p+q) parts.2)) = x
    have hb : SeedWalk.singleDigit (taps.2 0) = taps.2 :=
      SeedWalk.singleDigit.apply_symm_apply taps.2
    rw [hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [show (taps.1,taps.2) = taps from rfl, Equiv.apply_symm_apply]
    exact Equiv.apply_symm_apply _ _
  right_inv := by
    rintro ⟨v,b,s⟩
    simp only [Ingress.fields, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rfl

def pad {p : ℕ} (q : ℕ) (i : Fin (2^p)) : Fin (2^(p+q)) :=
  Fin.castLE (Nat.pow_le_pow_right (by omega) (by omega)) i

def seats (p q : ℕ) : Loc p q → Bool × Fin (2^(p+q))
  | .inl i => (false,pad q i)
  | .inr i => (true,i)

theorem room_bus {u n : ℕ} (h : n ≤ 2^u) (p q : ℕ) (x : Fin n) (i : Loc p q) :
    room u p q (bus (indexLabel h) p q (x,i)) = (Fin.castLE h x,seats p q i) := by
  cases i with
  | inl i =>
    have hs : indexBits (p+q) (fun j => i.val.testBit j.val) = pad q i :=
      indexBits_digits (p+q) (pad q i)
    simp [room, Ingress.fields, bus, SeedWalk.joinDigits, indexLabel, indexBits_digits,
      slotNumber, auxiliary, seats, hs]
  | inr i =>
    have hs : indexBits (p+q) (fun j => i.val.testBit j.val) = i :=
      indexBits_digits (p+q) i
    simp [room, Ingress.fields, bus, SeedWalk.joinDigits, indexLabel, indexBits_digits,
      slotNumber, auxiliary, seats, hs]

theorem seats_or {p q : ℕ} (z : Bool × Fin (2^(p+q))) :
    (∃ i, seats p q i = z) ∨ (z.1 = false ∧ 2^p ≤ z.2.val) := by
  rcases z with ⟨b,i⟩
  cases b with
  | false =>
    by_cases h : i.val < 2^p
    · exact Or.inl ⟨.inl ⟨i.val,h⟩, Prod.ext rfl (Fin.ext rfl)⟩
    · exact Or.inr ⟨rfl, Nat.le_of_not_gt h⟩
  | true => exact Or.inl ⟨.inr i, rfl⟩

theorem pad_zero (p q : ℕ) : pad (p := p) q 0 = 0 := by
  apply Fin.ext
  simp [pad]

end PathPrinting.Physical.Halo
