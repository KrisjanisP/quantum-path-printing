module

public import PathPrinting.AddressTap

@[expose] public section
namespace PathPrinting.Physical
variable {A X : Type} {r l d m j : ℕ}

inductive Op (A X : Type) (r l d : ℕ) where
  | localOp (g : Bool → Equiv.Perm (Attached A X r l d))
  | call (i : Option (Fin l))

abbrev Script (A X : Type) (r l d : ℕ) := List (Op A X r l d)

namespace Script

def eval : Script A X r l d → (A → Word r) → Bool → Equiv.Perm (Attached A X r l d)
  | [], _, _ => Equiv.refl _
  | .localOp g :: p, O, b => (g b).trans (eval p O b)
  | .call i :: p, O, b => (access X l d i O).trans (eval p O b)

def count : Script A X r l d → ℕ
  | [] => 0
  | .localOp _ :: p => count p
  | .call _ :: p => count p + 1

theorem count_nil : count ([] : Script A X r l d) = 0 := rfl

theorem count_append (p q : Script A X r l d) : count (p ++ q) = count p + count q := by
  induction p with
  | nil => simp [count]
  | cons a p ih => cases a <;> simp [count, ih, Nat.add_comm, Nat.add_left_comm]

theorem eval_append (p q : Script A X r l d) (O : A → Word r) (b : Bool) :
    eval (p ++ q) O b = (eval p O b).trans (eval q O b) := by
  induction p with
  | nil => simp [eval]
  | cons a p ih => cases a <;> simp [eval, ih, Equiv.trans_assoc]

def inverse : Script A X r l d → Script A X r l d
  | [] => []
  | .localOp g :: p => inverse p ++ [.localOp (fun b => (g b).symm)]
  | .call i :: p => inverse p ++ [.call i]

theorem count_inverse (p : Script A X r l d) : count (inverse p) = count p := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a <;> simp [inverse, count_append, count, ih]

theorem length_inverse (p : Script A X r l d) : (inverse p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a <;> simp [inverse, ih]

theorem eval_inverse (p : Script A X r l d) (O : A → Word r) (b : Bool) :
    eval (inverse p) O b = (eval p O b).symm := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases a <;> simp [inverse, eval_append, eval, ih, access_inverse]

end Script

theorem Network.compile {f : Family A (Attached A X r l d) r}
    (h : Network A X r l d m j f) :
    ∃ p : Script A X r l d, Script.count p = m ∧ p.length = m+j ∧ Script.eval p = f := by
  induction h with
  | localOp g => exact ⟨[.localOp g], rfl, rfl, by funext O b; simp [Script.eval]⟩
  | call i => exact ⟨[.call i], rfl, rfl, by funext O b; simp [Script.eval]⟩
  | @seq m n j k f g hf hg ihf ihg =>
    obtain ⟨p, hp, hlp, hep⟩ := ihf
    obtain ⟨q, hq, hlq, heq⟩ := ihg
    refine ⟨p ++ q, ?_, ?_, ?_⟩
    · simp [Script.count_append, hp, hq]
    · simp [hlp, hlq, Nat.add_comm, Nat.add_left_comm]
    · funext O b
      simp [Script.eval_append, hep, heq]
  | rev h ih =>
    obtain ⟨p, hp, hl, he⟩ := ih
    refine ⟨Script.inverse p, ?_, ?_, ?_⟩
    · simpa [Script.count_inverse] using hp
    · simpa [Script.length_inverse] using hl
    · funext O b
      simp [Script.eval_inverse, he]
  | skip => exact ⟨[], rfl, rfl, rfl⟩

theorem Computes.script {home : A} {g : Family A (Tape X r l d) r}
    (h : Computes home m j g) :
    ∃ p : Script A X r l d, Script.count p = m ∧ p.length = m+j ∧
      ∀ O b x, Script.eval p O b (x,home) = (g O b x,home) := by
  obtain ⟨f, hf, hh⟩ := h
  obtain ⟨p, hp, hl, he⟩ := hf.compile
  exact ⟨p, hp, hl, by simpa [he] using hh⟩

end PathPrinting.Physical
