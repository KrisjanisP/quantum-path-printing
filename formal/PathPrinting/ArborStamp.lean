module

public import PathPrinting.ArborSocketBits

@[expose] public section
namespace PathPrinting.Physical.Ingress

variable {I J : Type} {d r l : ℕ}

/-- XOR a word computed from the read-only source and address, one bit at a time. -/
def stamp (I : Type) (r l : ℕ) (f : Word d → J → Word d) : Script (I × J) (Word d) r l d :=
  (List.finRange d).map fun i => .localOp fun b =>
    let act (z : Attached (I × J) (Word d) r l d) : Attached (I × J) (Word d) r l d :=
      let x := z.1.1.1
      let v := z.1.1.2
      let j := z.2.2
      (((x, Function.update v i (v i ^^ (b && f x j i))), z.1.2), z.2)
    Function.Involutive.toPerm act (by
      rintro ⟨⟨⟨x,v⟩,ys⟩,a,j⟩
      simp [act, Function.update_idem, Function.update_eq_self])

theorem stamp_size (I : Type) (r l : ℕ) (f : Word d → J → Word d) :
    (stamp I r l f).count = 0 ∧ (stamp I r l f).length = d := by
  constructor
  · unfold stamp
    generalize List.finRange d = is
    induction is with
    | nil => rfl
    | cons i is ih => exact ih
  · simp [stamp]

theorem stamp_eval (f : Word d → J → Word d) (O : I × J → Word r) (on : Bool)
    (x v : Word d) (ys : Replies r l) (a : I) (j : J) :
    (stamp I r l f).eval O on (((x,v),ys),a,j) =
      (((x,xorWord v (if on then f x j else zero d)),ys),a,j) := by
  let w (is : List (Fin d)) : Word d :=
    fun k => v k ^^ (if k ∈ is then on && f x j k else false)
  have hw : w (List.finRange d) = xorWord v (if on then f x j else zero d) := by
    funext k
    cases on <;> simp [w, xorWord, zero, List.mem_finRange]
  rw [← hw]
  unfold stamp w
  clear hw w
  have hn := List.nodup_finRange d
  generalize List.finRange d = is at hn ⊢
  induction is generalizing v with
  | nil =>
    change (((x,v),ys),a,j) = _
    simp
  | cons i is ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hn
    change Script.eval (is.map _) O on
      (((x, Function.update v i (v i ^^ (on && f x j i))),ys),a,j) = _
    rw [ih _ ht]
    refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
    funext k
    by_cases h : k = i
    · subst k
      simp [hi]
    · simp [h]

end PathPrinting.Physical.Ingress
