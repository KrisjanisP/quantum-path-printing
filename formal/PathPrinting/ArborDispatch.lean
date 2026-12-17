module

public import PathPrinting.ArborRouter

@[expose] public section
namespace PathPrinting.Physical.Selector

variable {A X : Type} {n u p r l d : ℕ}

/-- Read-only selector inputs for the first query and the subsequent lanes. -/
structure Wiring (X : Type) (u p r l : ℕ) where
  first : X → Input u p
  rest : X → Word r → Fin l → Input u p

namespace Wiring
variable (c : Wiring X u p r l)

def sweep (n : ℕ) (home : Word (u+p)) : List (Fin l) → Script (Label u p) X r l d
  | [] => []
  | i :: is => tap n home (fun x => c.rest x.1.1 x.2.1 i) (some i) ++ sweep n home is

def load (n : ℕ) (home : Word (u+p)) : Script (Label u p) X r l d :=
  tap n home (fun x => c.first x.1.1) none ++ c.sweep n home (List.finRange l)

/-- After the two groups of XORs and address gates, just one register-wide
operation remains: the controlled copy. -/
def execute (n : ℕ) (home : Word (u+p)) (copy : Bool → Equiv.Perm (Tape X r l d)) :
    Script (Label u p) X r l d :=
  let t := c.load n home
  t ++ Script.free copy ++ Script.inverse t

theorem sweep_size (n : ℕ) (home : Word (u+p)) (is : List (Fin l)) :
    let t := c.sweep (d := d) n home is
    t.count = is.length ∧ t.length = is.length*(1+2*(program u p n).length) := by
  induction is with
  | nil => simp [sweep,Script.count]
  | cons i is ih =>
    dsimp only at ih ⊢
    rw [sweep,Script.count_append,List.length_append,(tap_size _ _ _ _).1,
      (tap_size _ _ _ _).2,ih.1,ih.2,List.length_cons,Nat.succ_mul is.length]
    exact ⟨Nat.add_comm _ _,Nat.add_comm _ _⟩

theorem execute_size (n : ℕ) (home : Word (u+p)) (copy : Bool → Equiv.Perm (Tape X r l d)) :
    let t := c.execute n home copy
    t.count = 2*(l+1) ∧ t.length = 2*(l+1) + 4*(l+1)*(program u p n).length + 1 := by
  have hs := c.sweep_size (d := d) n home (List.finRange l)
  dsimp only at hs ⊢
  rw [execute]
  simp only [Script.count_append,Script.count_inverse,Script.length_inverse,List.length_append,
    load,(tap_size _ _ _ _).1,(tap_size _ _ _ _).2,hs.1,hs.2,List.length_finRange,
    Script.free,Script.count,List.length_cons,List.length_nil]
  constructor <;> ring

variable (f : A ↪ Word (u+p)) [DecidableEq A] (hn : n ≤ 2^u) (home : A)
  (first : X → A) (rest : X → Word r → Fin l → A)
  (hf : ∀ x, pick n (c.first x) = f (first x))
  (hr : ∀ x y i, pick n (c.rest x y i) = f (rest x y i))
  (W : Word (u+p) → Word r) (b : Bool)

include hn hr in
theorem sweep_frame (is : List (Fin l)) (z : Attached A X r l d) :
    (c.sweep n (f home) is).eval (raw W) b (frame f z) =
      frame f ((Batch.routedSweep home rest is).eval (W ∘ f) b z) := by
  induction is generalizing z with
  | nil => rfl
  | cons i is ih =>
    rw [sweep,Batch.routedSweep,Script.eval_append,Script.eval_append,Equiv.trans_apply,
      Equiv.trans_apply,tap_frame f hn home _ (fun x => rest x.1.1 x.2.1 i)
        (fun x => hr x.1.1 x.2.1 i),ih]

include hn hf hr

theorem load_frame (z : Attached A X r l d) :
    (c.load n (f home)).eval (raw W) b (frame f z) =
      frame f ((numericTapScript home (fun x => first x.1.1) none ++
        Batch.routedSweep home rest (List.finRange l)).eval (W ∘ f) b z) := by
  rw [load,Script.eval_append,Script.eval_append,Equiv.trans_apply,Equiv.trans_apply,
    tap_frame f hn home _ (fun x => first x.1.1) (fun x => hf x.1.1),
    c.sweep_frame f hn home rest hr]

theorem execute_frame (out : Bool → X → Replies r l → Word d) (z : Attached A X r l d) :
    (c.execute n (f home) (fun j => (Batch.mk first rest (out j)).copy)).eval
        (raw W) b (frame f z) =
      frame f ((Batch.controlledScript home first rest out).eval (W ∘ f) b z) := by
  have he := c.load_frame (d := d) f hn home first rest hf hr W b
  rw [← Batch.routedScript_eq]
  simp only [execute,Batch.routedScript,Script.eval_append,Script.eval_inverse,Equiv.trans_apply]
  apply (Equiv.symm_apply_eq _).mpr
  simp only [he]
  simp only [Script.eval_append,Equiv.apply_symm_apply]
  rfl

end Wiring
end PathPrinting.Physical.Selector
