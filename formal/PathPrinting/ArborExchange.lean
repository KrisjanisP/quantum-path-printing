module

public import PathPrinting.ArborCapture

@[expose] public section
namespace PathPrinting.Physical

variable {A : Type} {d r l : ℕ}

def exchangeBitAct (i : Fin d) (on : Bool) (x : Bay d r l) : Bay d r l :=
  if on then ((Function.update x.1.1 i (x.1.2 i), Function.update x.1.2 i (x.1.1 i)), x.2)
  else x

theorem exchangeBitAct_involutive (i : Fin d) (on : Bool) :
    Function.Involutive (exchangeBitAct (r := r) (l := l) i on) := by
  rintro ⟨⟨x, y⟩, z⟩
  cases on <;> simp [exchangeBitAct, Function.update_idem, Function.update_eq_self]

def exchangeBit (i : Fin d) (on : Bool) : Equiv.Perm (Bay d r l) :=
  Function.Involutive.toPerm (exchangeBitAct i on) (exchangeBitAct_involutive i on)

def exchangeBits (is : List (Fin d)) : Script A (Word d) r l d :=
  is.flatMap fun i => Script.free (exchangeBit i)

/-- One sector-controlled swap of the request and destination bits at each
index, with neither a reply-bank operation nor an oracle call. -/
def exchangeScript (A : Type) (d r l : ℕ) : Script A (Word d) r l d :=
  exchangeBits (List.finRange d)

theorem exchangeScript_count (A : Type) (d r l : ℕ) :
    (exchangeScript A d r l).count = 0 := by
  unfold exchangeScript
  generalize List.finRange d = is
  induction is with
  | nil => rfl
  | cons i is ih =>
    change (exchangeBits is : Script A (Word d) r l d).count = 0
    exact ih

theorem exchangeScript_length (A : Type) (d r l : ℕ) :
    (exchangeScript A d r l).length = d := by
  have h (is : List (Fin d)) : (exchangeBits is : Script A (Word d) r l d).length = is.length := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      change (exchangeBits is : Script A (Word d) r l d).length + 1 = is.length + 1
      rw [ih]
  rw [exchangeScript, h, List.length_finRange]

private theorem exchangeBits_eval (O : A → Word r) (on : Bool)
    (is : List (Fin d)) (hn : is.Nodup) (x y : Word d) (z : Replies r l) (a : A) :
    (exchangeBits is).eval O on (((x, y), z), a) =
      (((fun j => if on ∧ j ∈ is then y j else x j,
         fun j => if on ∧ j ∈ is then x j else y j), z), a) := by
  induction is generalizing x y with
  | nil =>
    change (((x, y), z), a) = _
    simp
  | cons i is ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hn
    change (exchangeBits is).eval O on (exchangeBitAct i on ((x, y), z), a) = _
    cases on with
    | false =>
      change (exchangeBits is).eval O false (((x, y), z), a) = _
      rw [ih ht]
      simp
    | true =>
      change (exchangeBits is).eval O true
        (((Function.update x i (y i), Function.update y i (x i)), z), a) = _
      rw [ih ht]
      refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) rfl) rfl
      all_goals
        funext j
        by_cases h : j = i
        · subst j
          simp [hi]
        · simp [h]

theorem exchangeScript_eval (O : A → Word r) (on : Bool) (x : Bay d r l) (a : A) :
    (exchangeScript A d r l).eval O on (x, a) = (cross d r l on x, a) := by
  rcases x with ⟨⟨x, y⟩, z⟩
  rw [exchangeScript, exchangeBits_eval O on _ (List.nodup_finRange d)]
  cases on <;> simp [cross, List.mem_finRange]

end PathPrinting.Physical
