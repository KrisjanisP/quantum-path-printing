module

public import PathPrinting.TapeDigits

@[expose] public section
namespace PathPrinting.SeedWalk
open Hash

def register (u : ℕ) : ZMod (2^u) ≃ BitVec u :=
  (residue u).trans ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable {u : ℕ}

theorem register_add (x y : ZMod (2^u)) :
    register u (x+y) = register u x + register u y :=
  BitVec.eq_of_toNat_eq (ZMod.val_add x y)

theorem register_sub (x y : ZMod (2^u)) :
    register u (x-y) = register u x - register u y := by
  have h := register_add (x-y) y
  rw [sub_add_cancel] at h
  rw [h,BitVec.add_sub_cancel]

theorem register_one (u : ℕ) : register u 1 = 1#u :=
  BitVec.eq_of_toNat_eq (ZMod.val_one_eq_one_mod _)

def point (u : ℕ) : Torus u ≃ BitVec u × BitVec u :=
  (register u).prodCongr (register u)

theorem point_low (x : Torus u) (i : Fin u) :
    (point u x).1.getLsbD i.val = bitBool (torusWord u x ⟨i.val,by omega⟩) := by
  change x.1.val.testBit i.val = _
  rw [torusWord_low]
  cases x.1.val.testBit i.val <;> decide

theorem point_high (x : Torus u) (i : Fin u) :
    (point u x).2.getLsbD i.val = bitBool (torusWord u x ⟨u+i.val,by omega⟩) := by
  change x.2.val.testBit i.val = _
  rw [torusWord_high]
  cases x.2.val.testBit i.val <;> decide

end PathPrinting.SeedWalk
