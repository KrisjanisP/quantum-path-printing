module

public import PathPrinting.AddressBus
public import PathPrinting.MatrixPorts

@[expose] public section
noncomputable section
namespace PathPrinting.Physical

variable {V : Type} {p u : ℕ} {G : SimpleGraph V}

/-- Little-endian binary representation of a bounded slot number. -/
def digits (u : ℕ) : Fin (2^u) ↪ Word u where
  toFun i j := i.val.testBit j.val
  inj' := by
    intro x y h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < u
    · exact congrFun h ⟨i, hi⟩
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt
          (Nat.pow_le_pow_right (by omega) (by omega : u ≤ i))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le y.isLt
          (Nat.pow_le_pow_right (by omega) (by omega : u ≤ i)))]

theorem digits_val (u : ℕ) (i : Fin (2^u)) (j : Fin u) :
    digits u i j = i.val.testBit j.val := rfl

theorem digits_bijective (u : ℕ) : Function.Bijective (digits u) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨(digits u).injective, ?_⟩
  simp [Word]

/-- An optional value encoded by a presence bit and a zero-padded payload. -/
def flagged {X : Type} {b : ℕ} (e : X ↪ Word b) : Option X ↪ Word (1+b) where
  toFun x := Fin.append (fun _ : Fin 1 => x.isSome)
    (x.elim (fun _ : Fin b => false) e)
  inj' := by
    intro x y h
    have hb := congrFun h (Fin.castAdd b (0 : Fin 1))
    have hp : x.elim (fun _ : Fin b => false) e =
        y.elim (fun _ : Fin b => false) e := by
      funext i
      have hi := congrFun h (Fin.natAdd 1 i)
      simpa using hi
    cases x <;> cases y <;> simp_all

def unpack {X : Type} {b : ℕ} (e : X ↪ Word b) (w : Word (1+b)) : Option X :=
  Function.extend (flagged e) id (fun _ => none) w

theorem unpack_flagged {X : Type} {b : ℕ} (e : X ↪ Word b) (x : Option X) :
    unpack e (flagged e x) = x := by
  exact (flagged e).injective.extend_apply id (fun _ => none) x

def joined (label : V ↪ Word u) (p : ℕ) : V × Fin (2^p) ↪ Word (u+p) where
  toFun x := Fin.append (label x.1) (digits p x.2)
  inj' := by
    intro x y h
    apply Prod.ext
    · apply label.injective
      funext i
      have hi := congrFun h (Fin.castAdd p i)
      simpa using hi
    · apply (digits p).injective
      funext i
      have hi := congrFun h (Fin.natAdd u i)
      simpa using hi

def Ports.raw (P : Ports G p) (label : V ↪ Word u) (x : V × Fin (2^p)) :
    Word (1+(u+p)) :=
  flagged (joined label p) (P.ask x.1 x.2)

def Lists.raw (L : Lists G p) (label : V ↪ Word u) (x : V × Fin (2^p)) :
    Word (1+u) :=
  flagged label (L.neighbor x.1 x.2)

def matrixRaw (G : SimpleGraph V) (x : V × V) : Word 1 := by
  classical
  exact fun _ => decide (G.Adj x.1 x.2)

theorem matrixRaw_eq (G : SimpleGraph V) (x y : V) :
    matrixRaw G (x,y) 0 = true ↔ G.Adj x y := by
  classical
  simp [matrixRaw]

end PathPrinting.Physical
