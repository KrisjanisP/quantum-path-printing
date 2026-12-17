module

public import PathPrinting.HashNumeral
public import PathPrinting.Shears
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section
namespace PathPrinting

namespace Hash

/-- Low field first. The proof of the total width just reindexes the taps. -/
def fields {n : ℕ} (a b : ℕ) (h : a+b = n) : Bits n ≃ Bits a × Bits b where
  toFun x := (fun i => x ((Fin.castAdd b i).cast h),fun i => x ((Fin.natAdd a i).cast h))
  invFun x i := Fin.append x.1 x.2 (i.cast h.symm)
  left_inv := by
    subst n
    intro x
    exact Fin.append_castAdd_natAdd
  right_inv := by
    subst n
    rintro ⟨x,y⟩
    exact Prod.ext (funext fun i => by simp) (funext fun i => by simp)

def residue (u : ℕ) : ZMod (2^u) ≃ Fin (2^u) where
  toFun x := ⟨x.val,x.val_lt⟩
  invFun x := (x.val : ZMod (2^u))
  left_inv := ZMod.natCast_zmod_val
  right_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)

def coordinate (u : ℕ) : ZMod (2^u) ≃ Bits u :=
  (residue u).trans (numeral u).symm

theorem coordinate_bit (u : ℕ) (x : ZMod (2^u)) (i : Fin u) :
    coordinate u x i = if x.val.testBit i.val then 1 else 0 :=
  numeral_symm_apply u (residue u x) i

end Hash
namespace SeedWalk
open Hash

def torusWord (u : ℕ) : Torus u ≃ Bits (2*u) :=
  ((coordinate u).prodCongr (coordinate u)).trans (fields u u (by omega)).symm

theorem torusWord_low {u : ℕ} (x : Torus u) (i : Fin u) :
    torusWord u x ⟨i.val,by omega⟩ = if x.1.val.testBit i.val then 1 else 0 := by
  change Fin.append (coordinate u x.1) (coordinate u x.2) (Fin.castAdd u i) = _
  simp [coordinate_bit]

theorem torusWord_high {u : ℕ} (x : Torus u) (i : Fin u) :
    torusWord u x ⟨u+i.val,by omega⟩ = if x.2.val.testBit i.val then 1 else 0 := by
  change Fin.append (coordinate u x.1) (coordinate u x.2) (Fin.natAdd u i) = _
  rw [Fin.append_right,coordinate_bit]

end SeedWalk
end PathPrinting
