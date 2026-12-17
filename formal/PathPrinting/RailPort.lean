module

public import PathPrinting.RailBoard

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden.Rail.Chart
open Parity

variable {r q b n K p D : ℕ} {hk : K < n} (c : Chart hk r q) (a : Banks b p D)

private theorem retain (x y : Board r q b) (u : Fin n) (i : Fin (2^p))
    (he : (site a.hb (c.f.symm u) i.val).bind (look x) =
      (site a.hb (c.f.symm u) i.val).bind (look y))
    (v : Fin n) (j : Fin (2^p)) (h : (c.wiring a x).install.ask u i = some (v,j)) :
    (c.wiring a y).install.ask u i = some (v,j) := by
  obtain ⟨ha,hi,hj⟩ := ((c.wiring a x).query u i v j).mp h
  rw [hi] at he
  obtain ⟨hy,hu,hv⟩ := transport a.hb ((c.displayed x _ _).mp ha) he
  exact ((c.wiring a y).query u i v j).mpr ⟨hy,hi.trans hu,hj.trans hv⟩

theorem read_eq (x y : Board r q b) (u : Fin n) (i : Fin (2^p))
    (he : (site a.hb (c.f.symm u) i.val).bind (look x) =
      (site a.hb (c.f.symm u) i.val).bind (look y)) :
    (c.wiring a x).install.ask u i = (c.wiring a y).install.ask u i := by
  apply Option.ext
  rintro ⟨v,j⟩
  exact ⟨c.retain a x y u i he v j,c.retain a y x u i he.symm v j⟩

def slots_access : Access (fun x : Board r q b => slots (c.wiring a x).install) where
  site
    | .inl _ => none
    | .inr (u,i) => site a.hb (c.f.symm u) i.val
  agree := by
    rintro x y (u|⟨u,i⟩) he
    · simp only [slots,c.degree]
    · exact congrArg Sum.inr (c.read_eq a x y u i he)

def list_access : Access (fun x : Board r q 1 => lists (c.wiring Banks.list x).install.lists) where
  site := (c.slots_access Banks.list).site
  agree := by
    intro x y t he
    have h := (c.slots_access Banks.list).agree x y t he
    cases t with
    | inl u => exact congrArg Sum.inl (Sum.inl.inj h)
    | inr u => exact congrArg Sum.inr (congrArg (Option.map Prod.fst) (Sum.inr.inj h))

end PathPrinting.Hidden.Rail.Chart
