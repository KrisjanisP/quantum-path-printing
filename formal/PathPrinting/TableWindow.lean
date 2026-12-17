module

public import PathPrinting.FirstInvoice
public import PathPrinting.LabelInvoice

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open SimpleGraph Schedule
open scoped PathPrinting.GraphFlow Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (A : Search G)

theorem table_window {u r L k : ℕ} (hu : 20 ≤ u) (hn : Fintype.card V ≤ 2^u)
    (hr : r ≤ 10*u) (hl : L ≤ 10^8*u^2) (hk : k ≤ 10000*u^2)
    (hb : A.b ≤ 20*u) (hc : A.K ≤ 30*u) (hd : rounds V ≤ 14*u) :
    Fintype.card A.FreshRow ≤ (2^u)^100 ∧ A.testLimit k ≤ (2^u)^100 ∧
    Fintype.card (A.LabelSlot Unit r) ≤ (2^u)^100 ∧
    Fintype.card (A.LabelSlot (TagId r L) r) ≤ (2^u)^100 := by
  let z := 2^u
  have hz : 1048576 ≤ z := by
    dsimp [z]
    simpa using Nat.pow_le_pow_right (show 0 < 2 by omega) hu
  have hu' : u ≤ z := by
    dsimp [z]
    exact Nat.le_of_lt (Nat.lt_two_pow_self (n := u))
  have hlin : 30*u + 3 ≤ z^2 := by nlinarith
  have hb' : A.b + 2 ≤ z^2 := by nlinarith
  have hc' : A.K + 1 ≤ z^2 := by nlinarith
  have hd' : rounds V ≤ z^2 := by nlinarith
  have hzbig : 10^8 ≤ z^2 := by nlinarith
  have hu2 : u^2 ≤ z^2 := Nat.pow_le_pow_left hu' 2
  have hl' : L ≤ z^4 := by
    calc
      L ≤ 10^8*u^2 := hl
      _ ≤ z^2*z^2 := Nat.mul_le_mul hzbig hu2
      _ = z^4 := by ring
  have hk' : k ≤ z^4 := by
    calc
      k ≤ 10000*u^2 := hk
      _ ≤ z^2*z^2 := Nat.mul_le_mul (by omega) hu2
      _ = z^4 := by ring
  have hr' : 2^r ≤ z^10 := by
    calc
      2^r ≤ 2^(u*10) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = z^10 := by simp [z, ← pow_mul]
  have hz1 : 1 ≤ z := by omega
  have hz2 : 2 ≤ z := by omega
  have hadd {a b i : ℕ} (ha : a ≤ z^i) (hb : b ≤ z^i) :
      a+b ≤ z^(i+1) := by
    calc
      a+b ≤ z^i+z^i := Nat.add_le_add ha hb
      _ ≤ z^i*z := by nlinarith
      _ = z^(i+1) := by rw [pow_succ]
  have hpow {i j : ℕ} (h : i ≤ j) : z^i ≤ z^j :=
    Nat.pow_le_pow_right (by omega) h
  have hn' : Fintype.card V ≤ z := hn
  have hphase : Fintype.card (Phase V k) ≤ z^8 := by
    simp only [Phase, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_sum]
    have hsum : 3+k ≤ z^5 :=
      hadd (show 3 ≤ z^4 by nlinarith [show z ≤ z^4 from (by simpa using hpow (i := 1) (j := 4) (by omega))]) hk'
    have hm : rounds V * (3+k) ≤ z^7 := by
      calc
        _ ≤ z^2*z^5 := Nat.mul_le_mul hd' hsum
        _ = z^7 := by ring
    simpa [add_comm] using hadd (show 1 ≤ z^7 from one_le_pow₀ hz1) hm
  have hrow : Fintype.card A.FreshRow ≤ z^8 := by
    simp only [FreshRow, Fintype.card_prod, Fintype.card_fin, A.table_card.2]
    calc
      _ ≤ z^2 * (z^2*z^2*z^2) := by
        gcongr
      _ = z^8 := by ring
  have hone (i : ℕ) : 1 ≤ z^i := one_le_pow₀ hz1
  have htwo : 2 ≤ z^2 := by nlinarith
  have hn2 : (Fintype.card V)^2 ≤ z^2 := Nat.pow_le_pow_left hn' 2
  have hx : (Fintype.card V)^2 + 1 + 2*(A.b+2) ≤ z^5 := by
    have h₁ : (Fintype.card V)^2 + 1 ≤ z^3 := hadd hn2 (hone 2)
    have h₂ : 2*(A.b+2) ≤ z^4 := by
      calc
        _ ≤ z^2*z^2 := Nat.mul_le_mul htwo hb'
        _ = z^4 := by ring
    exact hadd (h₁.trans (hpow (by omega))) h₂
  have hinner : 2 + ((Fintype.card V)^2 + 1 + 2*(A.b+2))*(Fintype.card V)^2 ≤ z^8 := by
    have h : ((Fintype.card V)^2 + 1 + 2*(A.b+2))*(Fintype.card V)^2 ≤ z^7 := by
      calc
        _ ≤ z^5*z^2 := Nat.mul_le_mul hx hn2
        _ = z^7 := by ring
    exact hadd (htwo.trans (hpow (by omega))) h
  have htest : A.testLimit k ≤ z^18 := by
    unfold testLimit
    calc
      _ ≤ z^8*(z^2*z^8) := Nat.mul_le_mul hphase (Nat.mul_le_mul hc' hinner)
      _ = z^18 := by ring
  have hq : 2^r + 1 ≤ z^11 := hadd hr' (hone 10)
  have hmember : Fintype.card (Forest.MemberIndex A.K r) ≤ z^14 := by
    simp only [Forest.MemberIndex, Schedule.Index, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    have h₁ : (A.K+1)*2 ≤ z^4 := by
      calc
        _ ≤ z^2*z^2 := Nat.mul_le_mul hc' htwo
        _ = z^4 := by ring
    have h₂ : (A.K+1)*(2^r+1) ≤ z^13 := by
      calc
        _ ≤ z^2*z^11 := Nat.mul_le_mul hc' hq
        _ = z^13 := by ring
    exact hadd (h₁.trans (hpow (by omega))) h₂
  have htag : Fintype.card (TagId r L) ≤ z^26 := by
    simp only [TagId, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unit]
    have h₂ : (2^r)*(2^r) ≤ z^20 := by
      calc
        _ ≤ z^10*z^10 := Nat.mul_le_mul hr' hr'
        _ = z^20 := by ring
    have h₃ : 1 + (2^r + 2^r * 2^r) ≤ z^22 := by
      have h₄ : 2^r + 2^r * 2^r ≤ z^21 :=
        hadd (hr'.trans (hpow (by omega))) h₂
      exact hadd (hone 21) h₄
    calc
      _ ≤ z^4*z^22 := Nat.mul_le_mul hl' h₃
      _ = z^26 := by ring
  have hunit : Fintype.card (A.LabelSlot Unit r) ≤ z^14 := by
    simpa [LabelSlot] using hmember
  have hlabel : Fintype.card (A.LabelSlot (TagId r L) r) ≤ z^40 := by
    change Fintype.card (TagId r L × Forest.MemberIndex A.K r) ≤ z^40
    rw [Fintype.card_prod]
    calc
      _ ≤ z^26*z^14 := Nat.mul_le_mul htag hmember
      _ = z^40 := by ring
  exact ⟨hrow.trans (hpow (by omega)), htest.trans (hpow (by omega)),
    hunit.trans (hpow (by omega)), hlabel.trans (hpow (by omega))⟩

end PathPrinting.Forest.Search
