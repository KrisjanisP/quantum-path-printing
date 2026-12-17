module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
public import Mathlib.RingTheory.ZMod.UnitsCyclic

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Triad

open Polynomial

def span (k : ℕ) := 3 ^ k

def rank (k : ℕ) := 2 * span k

def modulus (k : ℕ) := cyclotomic (3 ^ (k + 1)) (ZMod 2)

theorem degree (k : ℕ) : (modulus k).natDegree = rank k := by
  rw [modulus, natDegree_cyclotomic, Nat.totient_prime_pow_succ Nat.prime_three]
  exact Nat.mul_comm _ _

theorem primitive (k : ℕ) : orderOf (2 : ZMod (3 ^ (k + 1))) = rank k := by
  have h₃ : orderOf (2 : ZMod 3) = 2 := by
    rw [orderOf_eq_iff (by decide : 0 < 2)]
    refine ⟨by decide, ?_⟩
    intro m hm hm₀
    have : m = 1 := by omega
    subst m
    decide
  let f := ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero k)) (ZMod 3)
  have hEven : 2 ∣ orderOf (2 : ZMod (3 ^ (k + 1))) := by
    have h := orderOf_map_dvd f.toMonoidHom (2 : ZMod (3 ^ (k + 1)))
    change orderOf (f 2) ∣ orderOf (2 : ZMod (3 ^ (k + 1))) at h
    have hf : f 2 = 2 := map_natCast f 2
    rwa [hf, h₃] at h
  have h := ZMod.orderOf_one_add_prime Nat.prime_three (by decide) k
  change orderOf (1 + 3 : ZMod (3 ^ (k + 1))) = span k at h
  have hSquare : (2 : ZMod (3 ^ (k + 1))) ^ 2 = 1 + 3 := by norm_num
  rw [← hSquare, orderOf_pow' _ (by decide : 2 ≠ 0), Nat.gcd_eq_right hEven] at h
  calc
    orderOf (2 : ZMod (3 ^ (k + 1))) = (orderOf (2 : ZMod (3 ^ (k + 1))) / 2) * 2 :=
      (Nat.div_mul_cancel hEven).symm
    _ = rank k := by rw [h, rank, Nat.mul_comm]

theorem irreducible (k : ℕ) : Irreducible (modulus k) := by
  have hcop : Nat.Coprime 2 (3 ^ (k + 1)) :=
    (show Nat.Coprime 2 3 by decide).pow_right _
  have hnd := Nat.prime_two.coprime_iff_not_dvd.mp hcop
  refine ZMod.irreducible_of_dvd_cyclotomic_of_natDegree hnd (dvd_refl _) ?_
  rw [degree, ← orderOf_injective _ Units.coeHom_injective,
    Units.coeHom_apply, ZMod.coe_unitOfCoprime]
  exact (primitive k).symm

end PathPrinting.Blocks.Triad
