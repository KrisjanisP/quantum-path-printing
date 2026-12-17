module

public import Mathlib.Data.Nat.Size
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PathPrinting

open scoped BigOperators

theorem payload_step (a b k U D : ℕ)
    (hba : b ≤ a) (hU : U ≤ 1024 * a) (hD : b ≤ D)
    (hacc : k * D^2 ≤ 16 * 1024^2 * U^2) :
    2^k.size * b^2 ≤ 2^45 * a^2 := by
  by_cases hk : k = 0
  · subst k
    simp only [Nat.size_zero, pow_zero, one_mul]
    have : b^2 ≤ a^2 := Nat.pow_le_pow_left hba 2
    nlinarith
  · have hs : 2^k.size ≤ 2*k := by
      have hp : 0 < k.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hk)
      have hh : 2^(k.size-1) ≤ k := Nat.lt_size.mp (by omega)
      have he : k.size = (k.size-1)+1 := by omega
      conv_lhs => rw [he, pow_succ]
      omega
    have hb : b^2 ≤ D^2 := Nat.pow_le_pow_left hD 2
    have hu : U^2 ≤ (1024*a)^2 := Nat.pow_le_pow_left hU 2
    have h1 : 2^k.size * b^2 ≤ (2*k) * D^2 :=
      Nat.mul_le_mul hs hb
    have h2 : (2*k) * D^2 ≤ 2 * (16 * 1024^2 * U^2) := by
      nlinarith [hacc]
    have h3 : 2 * (16 * 1024^2 * U^2) ≤ 2^45 * a^2 := by
      nlinarith [hu]
    exact h1.trans (h2.trans h3)

theorem payload_telescope (m k U D : ℕ → ℕ) (r : ℕ)
    (hmon : ∀ i, i < r → m (i+1) ≤ m i)
    (hU : ∀ i, i < r → U i ≤ 1024 * m i)
    (hD : ∀ i, i < r → m (i+1) ≤ D i)
    (hacc : ∀ i, i < r → k i * (D i)^2 ≤ 16 * 1024^2 * (U i)^2) :
    2^(∑ i ∈ Finset.range r, (k i).size) * (m r)^2 ≤ 2^(45*r) * (m 0)^2 := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hs := payload_step (m r) (m (r+1)) (k r) (U r) (D r)
        (hmon r (by omega)) (hU r (by omega)) (hD r (by omega)) (hacc r (by omega))
      have ih' := ih (fun i hi => hmon i (by omega)) (fun i hi => hU i (by omega))
        (fun i hi => hD i (by omega)) (fun i hi => hacc i (by omega))
      rw [Finset.sum_range_succ, pow_add, Nat.mul_succ, pow_add]
      calc
        (2 ^ (∑ i ∈ Finset.range r, (k i).size) * 2 ^ (k r).size) * m (r + 1)^2
            = 2 ^ (∑ i ∈ Finset.range r, (k i).size) *
                (2 ^ (k r).size * m (r + 1)^2) := by ring
        _ ≤ 2 ^ (∑ i ∈ Finset.range r, (k i).size) * (2^45 * m r^2) :=
          Nat.mul_le_mul_left _ hs
        _ = 2^45 * (2 ^ (∑ i ∈ Finset.range r, (k i).size) * m r^2) := by ring
        _ ≤ 2^45 * (2^(45*r) * m 0^2) := Nat.mul_le_mul_left _ ih'
        _ = (2^(45*r) * 2^45) * m 0^2 := by ring

theorem payload_length (m k U D : ℕ → ℕ) (r : ℕ)
    (hm : 0 < m r)
    (hmon : ∀ i, i < r → m (i+1) ≤ m i)
    (hU : ∀ i, i < r → U i ≤ 1024 * m i)
    (hD : ∀ i, i < r → m (i+1) ≤ D i)
    (hacc : ∀ i, i < r → k i * (D i)^2 ≤ 16 * 1024^2 * (U i)^2) :
    (∑ i ∈ Finset.range r, (k i).size) ≤ 45*r + 2*(m 0).size := by
  have ht := payload_telescope m k U D r hmon hU hD hacc
  have ha := Nat.lt_size_self (m 0)
  have hp : 0 < 2 ^ (45*r) := by positivity
  have hm2 : 1 ≤ (m r)^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt hm))
  have hsq : (m 0)^2 < (2^(m 0).size)^2 := Nat.pow_lt_pow_left ha (by decide)
  have hx : 2^(∑ i ∈ Finset.range r, (k i).size) <
      2^(45*r + 2*(m 0).size) := by
    calc
      2^(∑ i ∈ Finset.range r, (k i).size) ≤
          2^(∑ i ∈ Finset.range r, (k i).size) * (m r)^2 := by
            simpa using Nat.mul_le_mul_left (2^(∑ i ∈ Finset.range r, (k i).size)) hm2
      _ ≤ 2^(45*r) * (m 0)^2 := ht
      _ < 2^(45*r) * (2^(m 0).size)^2 := Nat.mul_lt_mul_of_pos_left hsq hp
      _ = 2^(45*r + 2*(m 0).size) := by
        simp only [pow_add, ← pow_mul, Nat.mul_comm]
  exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by decide)).mp hx)

theorem bucket_accepted (mF mV mD U D k : ℕ)
    (_hF : 0 < mF) (hk : k * mF < 16 * U)
    (hvol : mD^2 ≤ mF*mV) (hU : mV ≤ U) (hD : D ≤ 1024*mD) :
    k * D^2 ≤ 16 * 1024^2 * U^2 := by
  have hd : D^2 ≤ (1024*mD)^2 := Nat.pow_le_pow_left hD 2
  have h1 : k * D^2 ≤ k * (1024*mD)^2 := Nat.mul_le_mul_left _ hd
  have h2 : k * (1024*mD)^2 ≤ k * (1024^2*(mF*mV)) := by
    nlinarith [Nat.mul_le_mul_left k (Nat.mul_le_mul_left (1024^2) hvol)]
  have h3 : k * (1024^2*(mF*mV)) ≤ 16 * 1024^2 * U^2 := by
    have hh := Nat.mul_le_mul_right (1024^2*mV) (Nat.le_of_lt hk)
    have hv := Nat.mul_le_mul_left (16*1024^2*U) hU
    nlinarith
  exact h1.trans (h2.trans h3)

/-- Failure of every searched candidate forces the small-piece inequality.
The candidate existence hypothesis is only needed for nonempty pieces. -/
theorem bucket_skip (mF mV mD U D : ℕ) (searched : ℕ → Prop)
    (hdpos : 0 < mD)
    (hU : mV ≤ U) (_hUupper : U ≤ 1024*mV)
    (_hDlower : mD ≤ D) (hD : D ≤ 1024*mD)
    (hgood : 0 < mF → ∃ k, searched k ∧ k*mF < 16*U)
    (hfail : ∀ k, searched k → ¬ k*D^2 ≤ 16*1024^2*U^2) :
    mF*mV < mD^2 := by
  by_cases hf : mF = 0
  · subst mF
    simp only [zero_mul]
    exact pow_pos hdpos _
  · have hfpos : 0 < mF := Nat.pos_of_ne_zero hf
    obtain ⟨k, hk, hbound⟩ := hgood hfpos
    by_contra hn
    exact hfail k hk (bucket_accepted mF mV mD U D k hfpos hbound
      (Nat.le_of_not_gt hn) hU hD)

/-- Payload plus separately accounted metadata and disabling-array bits.
This does not include other working registers or workspace. -/
theorem stack_bits (m k U D : ℕ → ℕ) (r levels per extra n : ℕ)
    (hm : 0 < m r)
    (hmon : ∀ i, i < r → m (i+1) ≤ m i)
    (hU : ∀ i, i < r → U i ≤ 1024 * m i)
    (hD : ∀ i, i < r → m (i+1) ≤ D i)
    (hacc : ∀ i, i < r → k i * (D i)^2 ≤ 16 * 1024^2 * (U i)^2)
    (hr : r ≤ levels) (hextra : extra ≤ per*levels)
    (hroot : m 0 ≤ 2*n^2) :
    (∑ i ∈ Finset.range r, (k i).size) + extra ≤
      (45+per)*levels + 2*(1+2*n.size) := by
  have hl := payload_length m k U D r hm hmon hU hD hacc
  have hn := Nat.lt_size_self n
  have hsquare : n^2 < (2^n.size)^2 := Nat.pow_lt_pow_left hn (by decide)
  have hrootlt : m 0 < 2^(1+2*n.size) := by
    calc
      m 0 ≤ 2*n^2 := hroot
      _ < 2*(2^n.size)^2 := Nat.mul_lt_mul_of_pos_left hsquare (by decide)
      _ = 2^(1+2*n.size) := by
        simp only [pow_add, pow_one, ← pow_mul, Nat.mul_comm]
  have hsize : (m 0).size ≤ 1+2*n.size := Nat.size_le.mpr hrootlt
  nlinarith

end PathPrinting
