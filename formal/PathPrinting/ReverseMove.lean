module

public import PathPrinting.ReverseCut
public import PathPrinting.LongOrder
public import Mathlib.Data.Fintype.Perm

@[expose] public section
namespace PathPrinting.Hidden.Segment
variable {K n r : ℕ} {hk : K < n}

/-- Rank the labels, fixing both terminals and every isolate. -/
abbrev Orders (hk : K < n) :=
  {f : Equiv.Perm (Fin n) // f (first hk) = first hk ∧ ∀ u : Fin n, K ≤ u.val → f u = u}

theorem populated (hk : K < n) : Nonempty (Orders hk) :=
  ⟨⟨Equiv.refl _,rfl,fun _ _ => rfl⟩⟩

theorem start_rank (x : Orders hk) : (x.val (first hk)).val = 0 :=
  congrArg Fin.val x.property.1

theorem end_rank (x : Orders hk) : (x.val (last hk)).val = K :=
  congrArg Fin.val (x.property.2 _ le_rfl)

def turn (hr : 4*r ≤ K) (x : Orders hk) (d : Cuts r) : Orders hk := by
  refine ⟨x.val.trans (mirror hk hr d),?_,?_⟩
  · apply Fin.ext
    rw [Equiv.trans_apply,mirror_val,start_rank,rev_zero]
    rfl
  · intro u hu
    apply Fin.ext
    rw [Equiv.trans_apply,x.property.2 u hu,mirror_val,rev_last (hr.trans hu)]

theorem turn_val (hr : 4*r ≤ K) (x : Orders hk) (d : Cuts r) (u : Fin n) :
    ((turn hr x d).val u).val = rev d (x.val u).val := rfl

theorem turn_twice (hr : 4*r ≤ K) (x : Orders hk) (d : Cuts r) :
    turn hr (turn hr x d) d = x := by
  apply Subtype.ext
  apply Equiv.ext
  intro u
  exact Fin.ext (rev_rev d (x.val u).val)

def flip (hk : K < n) (hr : 4*r ≤ K) : Equiv.Perm (Orders hk × Cuts r) :=
  Function.Involutive.toPerm (fun z => (turn hr z.1 z.2,z.2)) (fun z =>
    Prod.ext (turn_twice hr z.1 z.2) rfl)

end PathPrinting.Hidden.Segment
