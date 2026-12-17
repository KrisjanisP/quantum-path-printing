module

public import PathPrinting.ArborGateRun
public import PathPrinting.ArborRefit
public import PathPrinting.ArborBindInput

@[expose] public section
namespace PathPrinting.Physical.LocalBit

/-- In the reader the sector is a single external wire. The only other
instructions besides a bit update are ordinary, unconditional oracle calls. -/
abbrev Deck (J : Type) (l : ℕ) := List (Gate Unit J ⊕ Option (Fin l))

namespace Deck
variable {A X Y I J T : Type} {r l d : ℕ}

def bits (c : List (Gate Unit J)) : Deck J l := c.map Sum.inl

variable [DecidableEq J] (e : Attached A X r l d ≃ Bits J)

def action (g : Gate Unit J) (b : Bool) : Equiv.Perm (Attached A X r l d) :=
  (e.trans (Function.Involutive.toPerm _ (g.inv (single b)))).trans e.symm

def op : Gate Unit J ⊕ Option (Fin l) → Op A X r l d
  | .inl g => .localOp (action e g)
  | .inr i => .call i

def script (c : Deck J l) : Script A X r l d := c.map (op e)

theorem length (c : Deck J l) : (script e c).length = c.length := List.length_map _

theorem append (c t : Deck J l) : script e (c ++ t) = script e c ++ script e t :=
  List.map_append

theorem reverse (c : Deck J l) : script e c.reverse = (script e c).inverse := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    rw [List.reverse_cons,append,ih]
    cases g <;> rfl

theorem bits_count (c : List (Gate Unit J)) : (script e (bits c)).count = 0 := by
  induction c with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem bits_eval (c : List (Gate Unit J)) (O : A → Word r) (b : Bool)
    (z : Attached A X r l d) :
    e ((script e (bits c)).eval O b z) = run (single b) c (e z) := by
  induction c generalizing z with
  | nil => rfl
  | cons g c ih =>
    change e ((script e (bits c)).eval O b (e.symm (g.act (single b) (e z)))) = _
    rw [ih,Equiv.apply_symm_apply]
    rfl

/-- Single-step agreement on all cells yields literal script equality,
so both the raw call schedule and the length are preserved. -/
theorem compile (c : List T) (f : T → Gate Unit J)
    (t : T → Bool → Equiv.Perm (Attached A X r l d))
    (h : ∀ g b z, (f g).act (single b) (e z) = e (t g b z)) :
    script e (bits (c.map f)) = c.map (fun g => Op.localOp (t g)) := by
  simp only [script,bits,List.map_map]
  apply List.map_congr_left
  intro g _
  change Op.localOp (action e (f g)) = _
  apply congrArg Op.localOp
  funext b
  apply Equiv.ext
  intro z
  exact e.symm_apply_eq.mpr (h g b z)

theorem stow (e : Attached (A × Y) X r l d ≃ Bits J) (c : Deck J l) :
    script e c = (script (Script.bundle.symm.trans e) c).stow := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    cases g with
    | inr i => exact congrArg (List.cons (.call i)) ih
    | inl g =>
      let a := Script.bundle.symm.trans e
      change Op.localOp (action e g) :: script e c =
        Op.localOp (fun b => Script.bundle.trans ((action a g b).trans Script.bundle.symm)) ::
          (script a c).stow
      refine congrArg₂ List.cons (congrArg Op.localOp ?_) ih
      funext b
      apply Equiv.ext
      intro z
      simp only [a,action,Equiv.trans_apply,Equiv.symm_trans_apply,Equiv.symm_symm,
        Equiv.symm_apply_apply]

end Deck
end PathPrinting.Physical.LocalBit
