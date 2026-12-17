module

public import PathPrinting.ArborFields

@[expose] public section
namespace PathPrinting.Physical.Ingress

variable {n u : ℕ}

def payload (u p q : ℕ) (y : Word (1+(u+p))) : Word (u+1+(p+q)) :=
  let a := ((SeedWalk.joinDigits 1 (u+p)).symm y).2
  let b := (SeedWalk.joinDigits u p).symm a
  SeedWalk.joinDigits (u+1) (p+q)
    (SeedWalk.joinDigits u 1 (b.1,zero _), SeedWalk.joinDigits p q (b.2,zero _))

theorem payload_eq (h : n ≤ 2^u) (p q : ℕ) (z : Request (Fin n) p) :
    payload u p q (flagged (joined (indexLabel h) p) (some z)) =
      bus (indexLabel h) p q (z.1,.inl z.2) := by
  change payload u p q (SeedWalk.joinDigits 1 (u+p)
    (fun _ => true, SeedWalk.joinDigits u p (indexLabel h z.1,digits p z.2))) = _
  simp only [payload, Equiv.symm_apply_apply]
  have hs : SeedWalk.joinDigits p q (digits p z.2,zero q) =
      fun i : Fin (p+q) => z.2.val.testBit i.val := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [SeedWalk.joinDigits, digits_val]
    · have hj : p ≤ (Fin.natAdd p j).val := by simp
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le z.2.isLt (Nat.pow_le_pow_right (by omega) hj))]
      simp [SeedWalk.joinDigits, zero]
  rw [hs]
  rfl

def deliver (u p q : ℕ) (x : Word (u+1+(p+q))) (a y : Word (1+(u+p))) (b : Bool) :=
  if Selector.flag a && Selector.flag y && b then payload u p q y else x

theorem deliver_eq (h : n ≤ 2^u) (p q : ℕ) (s : Fin n) (keep : Fin n → Fin n → Bool)
    (x : Word (u+1+(p+q))) (y : Option (Request (Fin n) p)) (b : Bool)
    (hb : ∀ v i w j, read h p q x = some (v,i) → y = some (w,j) → b = keep v w) :
    deliver u p q x (SeedWalk.joinDigits 1 (u+p)
      (fun _ => (read h p q x).isSome, joined (indexLabel h) p (busRequest h p q s x)))
      (flagged (joined (indexLabel h) p) y) b = busDeliver h p q keep x y := by
  have flag_join (f : Bool) (z : Word (u+p)) :
      Selector.flag (SeedWalk.joinDigits 1 (u+p) (fun _ => f,z)) = f := by
    rw [Selector.flag, Equiv.symm_apply_apply]
  have flag_reply : Selector.flag (flagged (joined (indexLabel h) p) y) = y.isSome :=
    flag_join y.isSome (y.elim (zero (u+p)) (joined (indexLabel h) p))
  rw [deliver, flag_join, flag_reply]
  unfold busDeliver
  cases hx : parseBus h p q x with
  | none =>
    have hr : read h p q x = none := by simp [read,hx]
    simp [hr]
  | some a =>
    rcases a with ⟨v,j⟩
    cases j with
    | inl i =>
      have hr : read h p q x = some (v,i) := by simp [read,hx]
      cases y with
      | none => simp [hr]
      | some z =>
        rcases z with ⟨w,j⟩
        rw [hb v i w j hr rfl]
        simp [hr,payload_eq]
    | inr i =>
      have hr : read h p q x = none := by simp [read,hx]
      simp [hr]

end PathPrinting.Physical.Ingress
