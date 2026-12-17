module

public import PathPrinting.BraidVertex
public import PathPrinting.RailPath
public import PathPrinting.ReverseModel

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden.Braid
open Rail
variable {n K r q m : ℕ} {hk : K < n}

/-- Every labelling with the prescribed terminal names. Distinct
labellings may describe the same input matrix. -/
abbrev Names (hk : K < n) (hr : 0 < r) (q : ℕ) :=
  {f : Point r q n ≃ Fin n // f (root hr false) = first hk ∧ f (root hr true) = last hk}

def chart (b : Chart hk r q) (y : Names hk b.hr q) : Chart hk r q :=
  { b with f := y.val, start := y.property.1, finish := y.property.2 }

namespace Setup
variable (c : Setup r q m)

def turn (y : Names hk c.hr q) (p : Pick r m) : Names hk c.hr q :=
  ⟨(c.perm p).symm.trans y.val,by
    change y.val (c.carry (inverse p) (root c.hr false)) = _ ∧
      y.val (c.carry (inverse p) (root c.hr true)) = _
    rw [c.carry_root,c.carry_root]
    exact y.property⟩

theorem turn_pos (y : Names hk c.hr q) (p : Pick r m) (i : Fin n) :
    (c.turn y p).val.symm i = c.carry p (y.val.symm i) := rfl

theorem turn_back (y : Names hk c.hr q) (p : Pick r m) :
    c.turn (c.turn y p) (inverse p) = y := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  change y.val (c.carry (inverse p) (c.carry p i)) = y.val i
  rw [c.carry_back]

def pair (hk : K < n) : Equiv.Perm (Names hk c.hr q × Pick r m) :=
  let f := fun z : Names hk c.hr q × Pick r m => (c.turn z.1 z.2,inverse z.2)
  have h : Function.Involutive f := fun z => Prod.ext (c.turn_back z.1 z.2) (inverse_twice z.2)
  h.toPerm f

def oracle (y : Names hk c.hr q) :=
  Physical.matrixRaw (SimpleGraph.comap y.val.symm (Rail.graph c.x))

theorem entrance (y : Names hk c.hr q) (p : Pick r m) :
    (c.turn y p).val (rail (target p.1 false) 0 0) = y.val (rail (home c.hr) 0 0) := by
  apply (c.turn y p).val.symm.injective
  rw [Equiv.symm_apply_apply,c.turn_pos,Equiv.symm_apply_apply]
  have he : c.carry (n := n) p (rail (home c.hr) 0 0) = rail (target p.1 false) 0 0 := by
    rw [← spot_left c.x (home c.hr),← spot_left c.x (home c.hr)]
    let v : Cell r := (lane c.hr p.1 .beam,0)
    change c.carry p (c.place v (Nat.succ_pos q)) = c.place (lane c.hr p.1 .west,0) (Nat.succ_pos q)
    simp only [c.carry_place,v,c.shift_lane,(move_ends c.e p.2).1,encode]
  exact he.symm

end Setup
end PathPrinting.Hidden.Braid
