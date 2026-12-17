module

public import PathPrinting.ArborCascade
public import PathPrinting.ArborNumbering
public import PathPrinting.ArborPort

@[expose] public section
namespace PathPrinting.Forest

/-- A fixed-width encoding whose decoder may reject unused words. -/
structure Pocket (A : Type) (w : ℕ) where
  put : A → Fin w → Bool
  get : (Fin w → Bool) → Option A
  get_put : ∀ a, get (put a) = some a

namespace Pocket

variable {A B : Type} {m n w : ℕ}

def total (c : Pocket A w) (a : A) : FieldCodec A w where
  put := c.put
  get x := (c.get x).getD a
  get_put x := by rw [c.get_put]; rfl

def ofCodec (c : FieldCodec A w) : Pocket A w where
  put := c.put
  get x := some (c.get x)
  get_put x := congrArg some (c.get_put x)

def pair (c : Pocket A m) (d : Pocket B n) : Pocket (A × B) (m+n) where
  put x := SeedWalk.joinDigits m n (c.put x.1,d.put x.2)
  get x := do
    let p := (SeedWalk.joinDigits m n).symm x
    let a ← c.get p.1
    let b ← d.get p.2
    return (a,b)
  get_put := by
    rintro ⟨a,b⟩
    simp only [Equiv.symm_apply_apply,c.get_put,d.get_put]
    rfl

def opt (c : Pocket A m) : Pocket (Option A) (1+m) where
  put x := SeedWalk.joinDigits 1 m
    (fun _ => x.isSome, match x with | none => fun _ => false | some a => c.put a)
  get x :=
    let p := (SeedWalk.joinDigits 1 m).symm x
    if p.1 0 then (c.get p.2).map some else some none
  get_put := by
    intro x
    cases x with
    | none => simp
    | some a => simp [c.get_put]

/-- Reuse the full-width numeral codec, then test membership in `Fin n`.
This needs no default element of `Fin n`. -/
def fin (n w : ℕ) (h : n ≤ 2^w) : Pocket (Fin n) w :=
  let c := FieldCodec.bounded (2^w) w (Nat.pow_pos (by decide)) le_rfl
  { put a := c.put (Fin.castLE h a)
    get x :=
      let a := c.get x
      if ha : a.val < n then some ⟨a.val,ha⟩ else none
    get_put := by
      intro a
      rw [c.get_put]
      simp [a.isLt] }

def boolean : Pocket Bool 1 := ofCodec (FieldCodec.ofEquiv SeedWalk.singleDigit)

def unit : Pocket Unit 0 where
  put _ i := i.elim0
  get _ := some ()
  get_put _ := rfl

def flags (n : ℕ) : Pocket (Finset (Fin n)) n where
  put s i := decide (i ∈ s)
  get x := some (Finset.univ.filter fun i => x i = true)
  get_put s := by
    congr 1
    ext i
    simp

/-- Store a wire by its sorted endpoint names. A decoded pair must be
in range and off the diagonal to represent a wire. -/
def wire (n u : ℕ) (h : n ≤ 2^u) : Pocket (Search.Wire (Fin n)) (u+u) :=
  let c := (fin n u h).pair (fin n u h)
  { put e := c.put (sortedEnds e.val)
    get x := (c.get x).bind fun p =>
      if hp : p.1 ≠ p.2 then
        some ⟨s(p.1,p.2),(SimpleGraph.mem_edgeSet (G := ⊤)).mpr
          ((SimpleGraph.top_adj p.1 p.2).mpr hp)⟩
      else none
    get_put := by
      intro e
      have he : s((sortedEnds e.val).1,(sortedEnds e.val).2) = e.val := by
        rw [← namedEnds_sorted]
        exact namedEnds_spec _
      have hm : s((sortedEnds e.val).1,(sortedEnds e.val).2) ∈
          (⊤ : SimpleGraph (Fin n)).edgeSet := by
        rw [he]
        exact e.property
      have hd := (SimpleGraph.top_adj _ _).mp ((SimpleGraph.mem_edgeSet (G := ⊤)).mp hm)
      simp only [c.get_put,Option.bind,dite_eq_left hd]
      exact congrArg (some : Search.Wire (Fin n) → _) (Subtype.ext he) }

end Pocket
end PathPrinting.Forest

namespace PathPrinting.Dialogue.Stepper

open Forest

variable {Ω A S : Type} {q : Menu Ω} {w : ℕ}

/-- Use the starting state as the fallback for an unused state code. -/
def stow (p : Stepper q A S) (c : Pocket S w) : Stepper q A (Fin w → Bool) :=
  p.pack (c.total p.start)

theorem Realizes.stow {p : Stepper q A S} {t : Dialogue q A} (h : p.Realizes t)
    (c : Pocket S w) : (p.stow c).Realizes t :=
  h.pack (c.total p.start)

end PathPrinting.Dialogue.Stepper
