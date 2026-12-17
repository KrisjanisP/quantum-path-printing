module

public import PathPrinting.ArborCases
public import PathPrinting.NumericRoute

@[expose] public section
namespace PathPrinting.Physical.Selector

variable {A X : Type} {n u p r l d : ℕ}

abbrev Store (X : Type) (r l d u p : ℕ) := Attached (Label u p) X r l d

def frame (f : A ↪ Word (u+p)) : Attached A X r l d ↪ Store X r l d u p where
  toFun z := (z.1,blank (f z.2))
  inj' := by
    intro x y he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg (fun z : Store X r l d u p => z.2.2.2.1) he
    exact Prod.ext h₁ (f.injective h₂)

def raw (W : Word (u+p) → Word r) (y : Label u p) := W y.2.2.1

/-- Every gate uses the same read-only wires. Only the address component
of `Label` connects to the raw XOR, even on a dirty word. -/
def switches (home : Word (u+p)) (read : Tape X r l d → Input u p)
    (c : Code u p) : Script (Label u p) X r l d :=
  c.map fun g => .localOp fun _ => Equiv.prodCongrRight fun x =>
    involutionPerm (g.act home (read x)) (g.act_involutive home (read x))

theorem switches_run (home : Word (u+p)) (read : Tape X r l d → Input u p)
    (c : Code u p) (O : Label u p → Word r) (b : Bool) (x : Store X r l d u p) :
    (switches home read c).eval O b x = (x.1,c.run home (read x.1) x.2) := by
  induction c generalizing x with
  | nil => rfl
  | cons g c ih => exact ih (x.1,g.act home (read x.1) x.2)

theorem switches_count (home : Word (u+p)) (read : Tape X r l d → Input u p)
    (c : Code u p) : (switches home read c).count = 0 := by
  induction c with
  | nil => rfl
  | cons g c ih => exact ih

def tap (n : ℕ) (home : Word (u+p)) (read : Tape X r l d → Input u p)
    (i : Option (Fin l)) : Script (Label u p) X r l d :=
  let t := switches home read (program u p n)
  t ++ [.call i] ++ t

theorem tap_size (n : ℕ) (home : Word (u+p)) (read : Tape X r l d → Input u p)
    (i : Option (Fin l)) :
    (tap n home read i).count = 1 ∧
      (tap n home read i).length = 1+2*(program u p n).length := by
  constructor
  · rw [tap,Script.count_append,Script.count_append,switches_count]
    rfl
  · simp only [tap,switches,List.length_append,List.length_cons,List.length_nil,List.length_map]
    omega

noncomputable section
variable (f : A ↪ Word (u+p))

theorem access_frame (i : Option (Fin l)) (W : Word (u+p) → Word r)
    (z : Attached A X r l d) :
    access X l d i (raw W) (frame f z) = frame f (access X l d i (W ∘ f) z) := by
  cases i <;> rfl

variable [DecidableEq A]

theorem swap_frame (home a z : A) :
    Equiv.swap (f home) (f a) (f z) = f (Equiv.swap home a z) := by
  simp only [Equiv.swap_apply_def, f.injective.eq_iff,apply_ite f]

variable (hn : n ≤ 2^u) (home : A) (read : Tape X r l d → Input u p)
  (atWire : Tape X r l d → A) (h : ∀ x, pick n (read x) = f (atWire x))

include hn h in
theorem switches_frame (W : Word (u+p) → Word r) (b : Bool) (z : Attached A X r l d) :
    (switches (f home) read (program u p n)).eval (raw W) b (frame f z) =
      frame f (numericTap home atWire z) := by
  rw [switches_run]
  change (z.1,(program u p n).run (f home) (read z.1) (blank (f z.2))) =
    (z.1,blank (f (Equiv.swap home (atWire z.1) z.2)))
  rw [program_run hn,h,swap_frame]

include hn h in
theorem tap_frame (i : Option (Fin l)) (W : Word (u+p) → Word r) (b : Bool)
    (z : Attached A X r l d) :
    (tap n (f home) read i).eval (raw W) b (frame f z) =
      frame f ((numericTapScript home atWire i).eval (W ∘ f) b z) := by
  simp only [tap,Script.eval_append,Equiv.trans_apply,Script.eval,Equiv.refl_apply,
    switches_frame f hn home read atWire h,access_frame]
  rfl

include hn h in
theorem tap_wave {H : Type} [Zero H] (i : Option (Fin l)) (W : Word (u+p) → Word r)
    (b : Bool) (v : Attached A X r l d → H) :
    Ripple.permute ((tap n (f home) read i).eval (raw W) b) (Ripple.inject (frame f) v) =
      Ripple.inject (frame f) (Ripple.permute ((numericTapScript home atWire i).eval (W ∘ f) b) v) :=
  Ripple.permute_inject _ _ _ (tap_frame f hn home read atWire h i W b) v

end
end PathPrinting.Physical.Selector
