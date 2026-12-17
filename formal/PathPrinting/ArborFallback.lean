module

public import PathPrinting.ArborAssemble

@[expose] public section
namespace PathPrinting.Physical.Ingress

variable {u p n w : ℕ}

def fallback (s : Word w) (y : Word (1+w)) : Word (1+w) :=
  Fin.append (fun _ : Fin 1 => Selector.flag y)
    (if Selector.flag y then ((SeedWalk.joinDigits 1 w).symm y).2 else s)

theorem fallback_eq (h : n ≤ 2^u) (p : ℕ) (s : Fin n)
    (z : Option (Request (Fin n) p)) :
    fallback (joined (indexLabel h) p (s,0)) (flagged (joined (indexLabel h) p) z) =
      SeedWalk.joinDigits 1 (u+p) (fun _ => z.isSome, joined (indexLabel h) p (z.getD (s,0))) := by
  cases z <;> simp [fallback, Selector.flag, flagged, SeedWalk.joinDigits]

def put (i : Fin (1+w)) (s : Word w) (y : Word (1+w)) (t : Word (1+w)) :
    Word (1+w) :=
  Function.update t i (t i ^^ fallback s y i)

theorem put_involutive (i : Fin (1+w)) (s : Word w) (y : Word (1+w)) :
    Function.Involutive (put i s y) := by
  intro t
  funext j
  by_cases hj : j = i
  · subst j
    simp [put]
  · simp [put, Function.update_of_ne hj]

private theorem put_foldl (is : List (Fin (1+w))) (hi : is.Nodup)
    (s : Word w) (y t : Word (1+w)) :
    is.foldl (fun t i => put i s y t) t =
      fun j => t j ^^ (if j ∈ is then fallback s y j else false) := by
  induction is generalizing t with
  | nil => simp
  | cons i is ih =>
    have hn := List.nodup_cons.mp hi
    rw [List.foldl_cons, ih hn.2]
    funext j
    by_cases hj : j = i
    · subst j
      simp [put, hn.1]
    · simp [put, hj]

theorem put_run (s : Word w) (y t : Word (1+w)) :
    (List.finRange (1+w)).foldl (fun t i => put i s y t) t = xorWord t (fallback s y) := by
  rw [put_foldl _ (List.nodup_finRange _)]
  change _ = fun j => t j ^^ fallback s y j
  simp [List.mem_finRange]

theorem fallback_lead (s : Word w) (y : Word (1+w)) :
    fallback s y (Fin.castAdd w (0 : Fin 1)) = y (Fin.castAdd w (0 : Fin 1)) := by
  simp [fallback, Selector.flag_bit]

theorem fallback_bit (s : Word w) (y : Word (1+w)) (j : Fin w) :
    fallback s y (Fin.natAdd 1 j) =
      if y (Fin.castAdd w (0 : Fin 1)) then y (Fin.natAdd 1 j) else s j := by
  rw [fallback, Fin.append_right, ← Selector.flag_bit y]
  cases Selector.flag y <;> rfl

end PathPrinting.Physical.Ingress
