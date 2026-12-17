module

public import PathPrinting.TapeDigits
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section
namespace PathPrinting.Forest

structure FieldCodec (A : Type) (w : ℕ) where
  put : A → Fin w → Bool
  get : (Fin w → Bool) → A
  get_put : ∀ a, get (put a) = a

namespace FieldCodec
variable {A B : Type} {m n : ℕ}

def ofEquiv (e : A ≃ (Fin m → Bool)) : FieldCodec A m where
  put := e
  get := e.symm
  get_put := e.left_inv

def pair (c : FieldCodec A m) (d : FieldCodec B n) : FieldCodec (A × B) (m+n) where
  put x := SeedWalk.joinDigits m n (c.put x.1, d.put x.2)
  get x := (c.get ((SeedWalk.joinDigits m n).symm x).1,
    d.get ((SeedWalk.joinDigits m n).symm x).2)
  get_put := by
    rintro ⟨a,b⟩
    simp only [Equiv.symm_apply_apply, c.get_put, d.get_put]

def opt (c : FieldCodec A m) : FieldCodec (Option A) (1+m) where
  put x := SeedWalk.joinDigits 1 m
    (fun _ => x.isSome, match x with | none => fun _ => false | some a => c.put a)
  get x :=
    let p := (SeedWalk.joinDigits 1 m).symm x
    if p.1 0 then some (c.get p.2) else none
  get_put := by
    intro x
    cases x with
    | none => simp
    | some a => simp [c.get_put]

def many (c : FieldCodec A m) (n : ℕ) : FieldCodec (Fin n → A) (n*m) where
  put x := ((Equiv.curry _ _ _).symm.trans
    (Equiv.piCongrLeft (fun _ => Bool)
      (finProdFinEquiv : Fin n × Fin m ≃ Fin (n*m)))) (fun i => c.put (x i))
  get x := fun i => c.get (((Equiv.curry _ _ _).symm.trans
    (Equiv.piCongrLeft (fun _ => Bool)
      (finProdFinEquiv : Fin n × Fin m ≃ Fin (n*m)))).symm x i)
  get_put := by
    intro x
    funext i
    simp only [Equiv.symm_apply_apply, c.get_put]

def bounded (n w : ℕ) (hp : 0 < n) (h : n ≤ 2^w) : FieldCodec (Fin n) w where
  put a := ((Hash.numeral w).symm.trans (SeedWalk.boolWord w)) (Fin.castLE h a)
  get x :=
    let a := ((Hash.numeral w).symm.trans (SeedWalk.boolWord w)).symm x
    if ha : a.val < n then ⟨a.val, ha⟩ else ⟨0, hp⟩
  get_put := by
    intro a
    simp only [Equiv.symm_apply_apply]
    simp

theorem injective (c : FieldCodec A m) : Function.Injective c.put := by
  intro a b h
  simpa only [c.get_put] using congrArg c.get h

end FieldCodec
end PathPrinting.Forest
