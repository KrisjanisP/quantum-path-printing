module

public import PathPrinting.ArborGateLift
public import PathPrinting.ArborExchange

@[expose] public section
namespace PathPrinting.Physical.LocalBit

variable {A : Type} {d r l : ℕ}

def exchangeRight (i : Fin d) : Gate Unit (Fin d ⊕ Fin d) :=
  Gate.binary (.inr i) (.input ()) (.work (.inl i)) (· && ·) (by simp) (by simp)

def exchangeLeft (i : Fin d) : Gate Unit (Fin d ⊕ Fin d) :=
  Gate.binary (.inl i) (.input ()) (.work (.inr i)) (· && ·) (by simp) (by simp)

/-- Three XOR updates on opposite wires at one index, all gated by the sector. -/
def exchangeBitCode (i : Fin d) : List (Gate Unit (Fin d ⊕ Fin d)) :=
  [exchangeRight i, exchangeLeft i, exchangeRight i]

def exchangeCode (d : ℕ) : List (Gate Unit (Fin d ⊕ Fin d)) :=
  (List.finRange d).flatMap exchangeBitCode

theorem exchangeCode_length (d : ℕ) : (exchangeCode d).length = 3 * d := by
  have h (is : List (Fin d)) : (is.flatMap exchangeBitCode).length = 3 * is.length := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ]
      exact Nat.add_comm _ _
  rw [exchangeCode, h, List.length_finRange]

private theorem exchangeRight_act (c : Bits Unit) (i : Fin d) (x y : Word d) :
    (exchangeRight i).act c (glue x y) =
      glue x (Function.update y i (y i ^^ (c () && x i))) := by
  rw [exchangeRight, Gate.binary_act]
  funext j
  rcases j with j | j <;>
    simp [Function.update_apply, glue, Source.get]

private theorem exchangeLeft_act (c : Bits Unit) (i : Fin d) (x y : Word d) :
    (exchangeLeft i).act c (glue x y) =
      glue (Function.update x i (x i ^^ (c () && y i))) y := by
  rw [exchangeLeft, Gate.binary_act]
  funext j
  rcases j with j | j <;>
    simp [Function.update_apply, glue, Source.get]

private theorem exchangeBitCode_run (c : Bits Unit) (i : Fin d)
    (x y : Word d) (z : Replies r l) :
    run c (exchangeBitCode i) (glue x y) =
      glue (exchangeBitAct i (c ()) ((x, y), z)).1.1
        (exchangeBitAct i (c ()) ((x, y), z)).1.2 := by
  change (exchangeRight i).act c
    ((exchangeLeft i).act c ((exchangeRight i).act c (glue x y))) = _
  simp only [exchangeRight_act, exchangeLeft_act, Function.update_self]
  cases c () with
  | false => simp [exchangeBitAct, Function.update_eq_self]
  | true =>
    funext j
    rcases j with j | j <;> by_cases h : j = i <;> simp [exchangeBitAct, glue, h]
    cases x i <;> cases y i <;> rfl

private theorem exchangeBits_eval_code (O : A → Word r) (c : Bits Unit)
    (is : List (Fin d)) (x y : Word d) (z : Replies r l) (a : A) :
    let w := run c (is.flatMap exchangeBitCode) (glue x y)
    (exchangeBits is).eval O (c ()) (((x, y), z), a) =
      (((w ∘ Sum.inl, w ∘ Sum.inr), z), a) := by
  induction is generalizing x y with
  | nil => rfl
  | cons i is ih =>
    change (exchangeBits is).eval O (c ()) (exchangeBitAct i (c ()) ((x, y), z), a) =
      (((_, _), z), a)
    simp only [List.flatMap_cons, run_append, exchangeBitCode_run c i x y z]
    cases hc : c () with
    | false => simpa [hc, exchangeBitAct] using ih x y
    | true =>
      simpa [hc, exchangeBitAct] using
        ih (Function.update x i (y i)) (Function.update y i (x i))

/-- Compile the exchange on arbitrary request and destination words without
touching replies or the oracle address. -/
theorem exchangeScript_eval_code (O : A → Word r) (c : Bits Unit)
    (x y : Word d) (z : Replies r l) (a : A) :
    let w := run c (exchangeCode d) (glue x y)
    (exchangeScript A d r l).eval O (c ()) (((x, y), z), a) =
      (((w ∘ Sum.inl, w ∘ Sum.inr), z), a) :=
  exchangeBits_eval_code O c (List.finRange d) x y z a

/-- The circuit swaps both word banks when enabled, and is the identity otherwise. -/
theorem run_exchangeCode (c : Bits Unit) (w : Bits (Fin d ⊕ Fin d)) :
    run c (exchangeCode d) w =
      if c () then glue (w ∘ Sum.inr) (w ∘ Sum.inl) else w := by
  let x := w ∘ Sum.inl
  let y := w ∘ Sum.inr
  have hw : glue x y = w := by funext j; cases j <;> rfl
  let z : Replies 0 0 := (fun i => i.elim0, fun i => i.elim0)
  have h := exchangeScript_eval_code (fun _ : Unit => z.1) c x y z ()
  dsimp only at h
  rw [exchangeScript_eval] at h
  have hp := congrArg (fun t : Attached Unit (Word d) 0 0 d =>
    glue t.1.1.1 t.1.1.2) h
  have hr : glue (run c (exchangeCode d) (glue x y) ∘ Sum.inl)
      (run c (exchangeCode d) (glue x y) ∘ Sum.inr) =
      run c (exchangeCode d) (glue x y) := by
    funext j
    cases j <;> rfl
  change glue (cross d 0 0 (c ()) ((x, y), z)).1.1
    (cross d 0 0 (c ()) ((x, y), z)).1.2 = _ at hp
  rw [hr, hw] at hp
  rw [← hp]
  cases c () <;> simp [cross, x, y, hw]

theorem run_exchangeCode_disabled (c : Bits Unit) (h : c () = false)
    (w : Bits (Fin d ⊕ Fin d)) : run c (exchangeCode d) w = w := by
  simp [run_exchangeCode, h]

@[simp] theorem exchangeCode_zero : exchangeCode 0 = [] := rfl

end PathPrinting.Physical.LocalBit
