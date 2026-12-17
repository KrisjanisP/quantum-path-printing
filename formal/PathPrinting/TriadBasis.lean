module

public import PathPrinting.TriadOrder
public import Mathlib.RingTheory.AdjoinRoot
public import PathPrinting.MaskLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Triad
open Thin Polynomial

abbrev F (k : ℕ) := AdjoinRoot (modulus k)
abbrev Vector (k : ℕ) := Fin (rank k) → ZMod 2
abbrev Seed (k : ℕ) := Fin (rank k+rank k) → Bool

instance modulus_irreducible (k : ℕ) : Fact (Irreducible (modulus k)) :=
  ⟨irreducible k⟩

def root (k : ℕ) : F k := AdjoinRoot.root (modulus k)

theorem rank_pos (k : ℕ) : 0 < rank k := by unfold rank span; positivity

def zeroTap (k : ℕ) : Fin (rank k) := ⟨0,rank_pos k⟩

def powers (k : ℕ) : Module.Basis (Fin (rank k)) (ZMod 2) (F k) :=
  (AdjoinRoot.powerBasis (irreducible k).ne_zero).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis_dim _).trans (degree k)))

theorem powers_eq (k : ℕ) (i : Fin (rank k)) : powers k i = root k ^ i.val := by
  rw [powers,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow,AdjoinRoot.powerBasis_gen]
  rfl

def coords (k : ℕ) : F k ≃ₗ[ZMod 2] Vector k := (powers k).equivFun

def digit : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv := by decide
  right_inv := by decide

def pack (k : ℕ) : (Fin (rank k) → Bool) ≃ F k :=
  (Equiv.piCongrRight (fun _ => digit)).trans (coords k).symm.toEquiv

/-- The two polynomials occupy successive blocks of the fair tape,
in order of increasing exponent within each block. -/
def decode (k : ℕ) : Seed k ≃ F k × F k :=
  (Fin.appendEquiv _ _).symm.trans (Equiv.prodCongr (pack k) (pack k))

theorem decode_left (k : ℕ) (z : Seed k) (i : Fin (rank k)) :
    coords k (decode k z).1 i = digit (z (Fin.castAdd (rank k) i)) := by
  change coords k ((coords k).symm _) i = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem decode_right (k : ℕ) (z : Seed k) (i : Fin (rank k)) :
    coords k (decode k z).2 i = digit (z (Fin.natAdd (rank k) i)) := by
  change coords k ((coords k).symm _) i = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

def sign (k : ℕ) (x : F k) : ℝ := if coords k x (zeroTap k) = 0 then 1 else -1

theorem sign_mul (k : ℕ) (x y : F k) : sign k (x+y) = sign k x * sign k y := by
  have aux (a b : ZMod 2) : (if a+b = 0 then (1:ℝ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
    have vals : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    have he : (1:ZMod 2)+1 = 0 := by decide
    rcases vals a with rfl|rfl <;> rcases vals b with rfl|rfl <;> simp [he]
  simp only [sign,map_add,Pi.add_apply,aux]

theorem sign_one (k : ℕ) : sign k 1 = -1 := by
  have he : powers k (zeroTap k) = 1 := by rw [powers_eq]; simp [zeroTap]
  rw [← he, sign, coords, Module.Basis.equivFun_self]
  simp

def event {I : Type} {d : ℕ} (k : ℕ) (idx : I × Fin d → ℕ) (z : Seed k) (i : I) :=
  unhit (bitSign (sign k) idx) (decode k z) i

theorem moments {I : Type} {d m : ℕ} (k : ℕ) (idx : I × Fin d → ℕ)
    (hi : Function.Injective idx) (hm : ∀ i, idx i < m) :
    Moments (flag (event k idx)) ((1/2:ℝ)^d) ((m:ℝ)*2^rank k) := by
  let _ : Fintype (F k) := Fintype.ofEquiv _ (pack k)
  have hcard : Fintype.card (F k) = 2^rank k := by
    rw [← Fintype.card_congr (pack k),Fintype.card_pi_const,Fintype.card_bool]
  have h := (field_moments (sign k) (by simp [sign]) (sign_mul k) ⟨1,sign_one k⟩
    (by intro x; unfold sign; split <;> simp) idx hi hm).relabel (decode k)
  rw [hcard,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

end PathPrinting.Blocks.Triad
