module

public import PathPrinting.ArborCapture

@[expose] public section
namespace PathPrinting.Physical

variable {I Z : Type} {d r l : ℕ}

/-- XOR one address-auxiliary bit into its matching destination bit
when the sector is enabled. -/
def latchBitAct (i : Fin d) (on : Bool)
    (q : Attached (I × Z × Word d) (Word d) r l d) :
    Attached (I × Z × Word d) (Word d) r l d :=
  let v := q.1.1.2
  let w := q.2.2.2
  (((q.1.1.1, Function.update v i (v i ^^ (if on then w i else false))), q.1.2), q.2)

def latchBit (i : Fin d) (on : Bool) : Equiv.Perm (Attached (I × Z × Word d) (Word d) r l d) :=
  Function.Involutive.toPerm (latchBitAct i on) (by
    rintro ⟨⟨⟨x, v⟩, ys⟩, a, z, w⟩
    simp [latchBitAct, Function.update_idem, Function.update_eq_self])

def latchBits (is : List (Fin d)) : Script (I × Z × Word d) (Word d) r l d :=
  is.map fun i => .localOp (latchBit i)

/-- The sector-controlled latch uses one local XOR per destination bit. -/
def latchScript (I Z : Type) (d r l : ℕ) : Script (I × Z × Word d) (Word d) r l d :=
  latchBits (List.finRange d)

theorem latchScript_count (I Z : Type) (d r l : ℕ) :
    (latchScript I Z d r l).count = 0 := by
  unfold latchScript
  generalize List.finRange d = is
  induction is with
  | nil => rfl
  | cons i is ih =>
    change (latchBits is : Script (I × Z × Word d) (Word d) r l d).count = 0
    exact ih

theorem latchScript_length (I Z : Type) (d r l : ℕ) :
    (latchScript I Z d r l).length = d := by
  simp [latchScript, latchBits]

private theorem latchBits_eval (O : I × Z × Word d → Word r) (on : Bool)
    (is : List (Fin d)) (hn : is.Nodup) (x v : Word d) (ys : Replies r l)
    (a : I) (z : Z) (w : Word d) :
    (latchBits is).eval O on (((x, v), ys), a, z, w) =
      (((x, fun j => v j ^^ (if on ∧ j ∈ is then w j else false)), ys), a, z, w) := by
  induction is generalizing v with
  | nil =>
    change (((x, v), ys), a, z, w) = _
    simp
  | cons i is ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hn
    change (latchBits is).eval O on
      (((x, Function.update v i (v i ^^ (if on then w i else false))), ys), a, z, w) = _
    rw [ih ht]
    refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
    funext j
    by_cases h : j = i
    · subst j
      simp [hi]
    · simp [h]

theorem latchScript_eval (O : I × Z × Word d → Word r) (on : Bool) (x v : Word d)
    (ys : Replies r l) (a : I) (z : Z) (w : Word d) :
    (latchScript I Z d r l).eval O on (((x, v), ys), a, z, w) =
      (((x, xorWord v (if on then w else zero d)), ys), a, z, w) := by
  rw [latchScript, latchBits_eval O on _ (List.nodup_finRange d)]
  cases on with
  | false => simp [xor_clear]
  | true => simp [List.mem_finRange]; rfl

end PathPrinting.Physical
