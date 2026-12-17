module

public import PathPrinting.MaskBits

@[expose] public section
namespace PathPrinting.Blocks.Thin.Grid
variable {c : Grid} {h : ℕ}

theorem fresh_le (hh : 8 ≤ h) (hw : c.w+1 ≤ 2^h) (hl : c.cap ≤ 2^h)
    (hg : 2^c.g ≤ 2^h) (ht : c.T+1 ≤ 2^h) : c.V ≤ 2^(32*h) := by
  let X : ℕ := 2^h
  have hX : 256 ≤ X := pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) hh
  have hX₁ : 1 ≤ X := by omega
  have hpow {i j : ℕ} (hij : i ≤ j) : X^i ≤ X^j := pow_le_pow_right₀ hX₁ hij
  have hsum {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) : X^i+X^j ≤ X^(k+1) := by
    calc
      X^i+X^j ≤ X^k+X^k := Nat.add_le_add (hpow hi) (hpow hj)
      _ = X^k*2 := by rw [Nat.mul_two]
      _ ≤ X^k*X := Nat.mul_le_mul_left _ (by omega)
      _ = X^(k+1) := (pow_succ _ _).symm
  have hup {x i : ℕ} (hx : x ≤ X^i) : up x ≤ X^i := by
    change 2^Nat.clog 2 x ≤ (2^h)^i
    rw [← pow_mul] at hx ⊢
    exact pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (Nat.clog_le_of_le_pow hx)
  have ht' : c.T/c.g+1 ≤ X :=
    (Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans ht
  have ha : c.a ≤ X^4 := by
    calc
      c.a = 2^c.g*(c.T/c.g+1)^2*2^c.g := rfl
      _ ≤ X*X^2*X := by gcongr
      _ = X^4 := by ring
  have hA : c.A ≤ X^6 := by
    calc
      c.A = 8*c.cap*c.a := by unfold A slack; ring
      _ ≤ X*X*X^4 := by
        exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) hl) ha
      _ = X^6 := by ring
  have hA' : c.A*64+4 ≤ X^8 := by
    calc
      c.A*64+4 ≤ X^6*X+X := by
        exact Nat.add_le_add (Nat.mul_le_mul hA (by omega)) (by omega)
      _ = X^7+X^1 := by rw [pow_one, pow_succ X 6]
      _ ≤ X^8 := hsum (by decide) (by decide)
  have hw' : 3*c.w+1 ≤ X^2 := by
    calc
      3*c.w+1 ≤ 3*(c.w+1) := by omega
      _ ≤ X*X := Nat.mul_le_mul (by omega) hw
      _ = X^2 := (pow_two _).symm
  have hf : c.factor ≤ X^18 := by
    unfold factor
    apply hup
    calc
      1+c.cap*((c.A*64+4)*(3*c.w+1)*c.A) ≤ X^0+X*(X^8*X^2*X^6) := by
        exact Nat.add_le_add (by rw [pow_zero])
          (Nat.mul_le_mul hl (Nat.mul_le_mul (Nat.mul_le_mul hA' hw') hA))
      _ = X^0+X^17 := by ring
      _ ≤ X^18 := hsum (by decide) (by decide)
  have hB : c.B ≤ X^21 := by
    calc
      c.B = c.A + 16*(c.w+1)*c.factor := rfl
      _ ≤ X^6+X*X*X^18 := by
        exact Nat.add_le_add hA (Nat.mul_le_mul (Nat.mul_le_mul (by omega) hw) hf)
      _ = X^6+X^20 := by ring
      _ ≤ X^21 := hsum (by decide) (by decide)
  have hw'' : 5*c.w+3 ≤ X^2 := by
    calc
      5*c.w+3 ≤ 5*(c.w+1) := by omega
      _ ≤ X*X := Nat.mul_le_mul (by omega) hw
      _ = X^2 := (pow_two _).symm
  calc
    c.V = 32*((5*c.w+3)*c.B) := rfl
    _ ≤ X*(X^2*X^21) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hw'' hB)
    _ = X^24 := by ring
    _ ≤ X^32 := hpow (by decide)
    _ = 2^(32*h) := by dsimp [X]; rw [← pow_mul, Nat.mul_comm h 32]

end PathPrinting.Blocks.Thin.Grid
