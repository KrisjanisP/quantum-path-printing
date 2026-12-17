module

public import PathPrinting.SwapQuery
public import PathPrinting.WireImage

@[expose] public section
noncomputable section
namespace PathPrinting.Physical

abbrev Replies (r l : ℕ) := Word r × (Fin l → Word r)

def clearReplies (r l : ℕ) : Replies r l := (zero r, fun _ => zero r)

structure Batch (A X : Type) (r l d : ℕ) where
  first : X → A
  rest : X → Word r → Fin l → A
  out : X → Replies r l → Word d

variable {A X : Type} {r l d : ℕ}

def Batch.answer (B : Batch A X r l d) (O : A → Word r) (x : X) :=
  let y := O (B.first x)
  B.out x (y, fun i => O (B.rest x y i))

theorem xor_cancel (a b : Word r) : xorWord (xorWord a b) b = a := by
  funext i
  change ((a i ^^ b i) ^^ b i) = a i
  cases a i <;> cases b i <;> rfl

abbrev Tape (X : Type) (r l d : ℕ) := (X × Word d) × Replies r l

def involutionPerm {T : Type} (f : T → T) (h : ∀ x, f (f x) = x) :
    Equiv.Perm T where
  toFun := f
  invFun := f
  left_inv := h
  right_inv := h

def Batch.lead (B : Batch A X r l d) (O : A → Word r) :
    Equiv.Perm (Tape X r l d) :=
  involutionPerm
    (fun s => (s.1, (xorWord s.2.1 (O (B.first s.1.1)), s.2.2)))
    (by
      intro s
      rcases s with ⟨⟨x, w⟩, ⟨y, ys⟩⟩
      simp only [xor_cancel])

def Batch.lane (B : Batch A X r l d) (O : A → Word r) (i : Fin l) :
    Equiv.Perm (Tape X r l d) :=
  involutionPerm
    (fun s => (s.1, (s.2.1, Function.update s.2.2 i
      (xorWord (s.2.2 i) (O (B.rest s.1.1 s.2.1 i))))))
    (by
      intro s
      rcases s with ⟨⟨x, w⟩, ⟨y, ys⟩⟩
      simp [xor_cancel])

def Batch.sweep (B : Batch A X r l d) (O : A → Word r) :
    List (Fin l) → Equiv.Perm (Tape X r l d)
  | [] => Equiv.refl _
  | i :: is => (B.lane O i).trans (B.sweep O is)

def Batch.copy (B : Batch A X r l d) : Equiv.Perm (Tape X r l d) :=
  involutionPerm
    (fun s => ((s.1.1, xorWord s.1.2 (B.out s.1.1 s.2)), s.2))
    (by
      intro s
      rcases s with ⟨⟨x, w⟩, replies⟩
      simp only [xor_cancel])

def Batch.run (B : Batch A X r l d) (O : A → Word r) :
    Equiv.Perm (Tape X r l d) :=
  let compute := (B.lead O).trans (B.sweep O (List.finRange l))
  (compute.trans B.copy).trans compute.symm

def Batch.calls (_B : Batch A X r l d) : ℕ :=
  2 * ((List.finRange l).length + 1)

theorem Batch.calls_eq (B : Batch A X r l d) : B.calls = 2 * (l + 1) := by
  simp [Batch.calls]

theorem replies_card (r l : ℕ) : Fintype.card (Replies r l) = 2 ^ (r * (l + 1)) := by
  simp [Replies, Word, Fintype.card_prod, ← Nat.pow_mul,
    Nat.mul_add, Nat.pow_add, Nat.mul_comm]

end PathPrinting.Physical
