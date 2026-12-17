module

public import PathPrinting.BitFields
public import PathPrinting.Spaced
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section
namespace PathPrinting.SeedWalk

/-- Concatenate two Boolean words, low indices first. -/
def joinDigits (m n : ℕ) : ((Fin m → Bool) × (Fin n → Bool)) ≃ (Fin (m+n) → Bool) where
  toFun x := Fin.append x.1 x.2
  invFun x := (fun i => x (Fin.castAdd n i), fun i => x (Fin.natAdd m i))
  left_inv := by rintro ⟨x,y⟩; exact Prod.ext (funext fun i => by simp) (funext fun i => by simp)
  right_inv x := Fin.append_castAdd_natAdd

def bitBool : ZMod 2 ≃ Bool := (Hash.residue 1).trans finTwoEquiv

def boolWord (n : ℕ) : Hash.Bits n ≃ (Fin n → Bool) :=
  Equiv.piCongrRight (fun _ => bitBool)

def singleDigit : Bool ≃ (Fin 1 → Bool) where
  toFun b := fun _ => b
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := by funext i; rw [Fin.eq_zero i]

def coinDigits : Coin ≃ (Fin 4 → Bool) :=
  ((singleDigit.prodCongr ((Hash.numeral 2).symm.trans (boolWord 2) |>.prodCongr singleDigit)).trans
    (Equiv.prodCongr (Equiv.refl _) (joinDigits 2 1))).trans (joinDigits 1 3)

theorem coinDigits_spec (d : Coin) :
    coinDigits d 0 = d.1 ∧ coinDigits d 1 = d.2.1.val.testBit 0 ∧
      coinDigits d 2 = d.2.1.val.testBit 1 ∧ coinDigits d 3 = d.2.2 := by
  rcases d with ⟨b,i,c⟩
  fin_cases i <;> cases b <;> cases c <;> decide

/-- Row-major indexing of a block and its four-bit commands. -/
def blockDigits (stride : ℕ) : (Fin stride → Fin 4 → Bool) ≃ (Fin (4*stride) → Bool) :=
  (Equiv.curry _ _ _).symm.trans
    ((Equiv.piCongrLeft (fun _ => Bool) (finProdFinEquiv : Fin stride × Fin 4 ≃ Fin (stride*4))).trans
      (Equiv.piCongrLeft (fun _ => Bool) (finCongr (by omega))))

def commandDigits (stride L : ℕ) : (Fin L → Fin stride → Coin) ≃ (Fin (4*stride*L) → Bool) :=
  (Equiv.piCongrRight (fun _ => (Equiv.piCongrRight (fun _ => coinDigits)).trans (blockDigits stride))).trans
    ((Equiv.curry _ _ _).symm.trans
      ((Equiv.piCongrLeft (fun _ => Bool) (finProdFinEquiv : Fin L × Fin (4*stride) ≃ Fin (L*(4*stride)))).trans
        (Equiv.piCongrLeft (fun _ => Bool) (finCongr (by simp [Nat.mul_comm])))))

def tapeDigits (u stride L : ℕ) : Tape (Torus u) Coin stride L ≃ (Fin (2*u + 4*stride*L) → Bool) :=
  ((torusWord u |>.trans (boolWord (2*u))).prodCongr (commandDigits stride L)).trans
    (joinDigits (2*u) (4*stride*L))

theorem tapeDigits_torus (u stride L : ℕ) (t : Tape (Torus u) Coin stride L) (i : Fin (2*u)) :
    tapeDigits u stride L t (Fin.castAdd (4*stride*L) i) = bitBool (torusWord u t.1 i) := by
  simp [tapeDigits, joinDigits, boolWord]

def rowDigit {m n : ℕ} (i : Fin m) (j : Fin n) : Fin (n*m) :=
  finCongr (Nat.mul_comm m n) (finProdFinEquiv (i,j))

theorem rowDigit_val {m n : ℕ} (i : Fin m) (j : Fin n) :
    (rowDigit i j).val = n*i.val+j.val := Nat.add_comm _ _

def commandTap (u : ℕ) {stride L : ℕ} (i : Fin L) (j : Fin stride) (k : Fin 4) :=
  Fin.natAdd (2*u) (rowDigit i (rowDigit j k))

theorem commandTap_val (u : ℕ) {stride L : ℕ} (i : Fin L) (j : Fin stride) (k : Fin 4) :
    (commandTap u i j k).val = 2*u+4*stride*i.val+4*j.val+k.val := by
  simp [commandTap,rowDigit_val,Nat.add_assoc]

theorem tapeDigits_command {u stride L : ℕ} (t : Tape (Torus u) Coin stride L)
    (i : Fin L) (j : Fin stride) (k : Fin 4) :
    tapeDigits u stride L t (commandTap u i j k) = coinDigits (t.2 i j) k := by
  change Fin.append _ (commandDigits stride L t.2) (Fin.natAdd _ _) = _
  rw [Fin.append_right]
  simp only [commandDigits,rowDigit,Equiv.trans_apply,Equiv.piCongrLeft_apply_apply]
  change blockDigits stride (fun j => coinDigits (t.2 i j)) (rowDigit j k) = _
  simp only [blockDigits,rowDigit,Equiv.trans_apply,Equiv.piCongrLeft_apply_apply]
  rfl

end PathPrinting.SeedWalk
