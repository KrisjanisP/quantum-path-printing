module

public import PathPrinting.RailSlot
public import PathPrinting.RailEdges

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden.Rail
open Parity

variable {r q b n : ℕ} {u v z : Point r q n} {x y : Board r q b}

theorem number_inj (hb : 0 < b) (hv : (graph x).Adj u v) (hz : (graph x).Adj u z)
    (he : number x u v = number x u z) : v = z := by
  have hr := congrArg (fun i => i / bank b u) he
  change number x u v / bank b u = number x u z / bank b u at hr
  rw [number_div hb,number_div hb] at hr
  exact tag_inj hv hz (by rw [← direction_rank hv,hr,direction_rank hz])

def site (hb : 0 < b) (u : Point r q n) (i : ℕ) : Option (Key r q b) :=
  (cell u (direction b u (i / bank b u))).map fun k =>
    (k.1,k.2,⟨i%b,Nat.mod_lt _ hb⟩)

theorem site_live (hb : 0 < b) (h : (graph x).Adj u v) {w : Row r} {j : Fin q}
    (hc : cell u (tag u v) = some (w,j)) :
    site hb u (number x u v) = some (w,j,(x w j).2) := by
  rw [site,number_div hb,direction_rank h,hc,Option.map_some]
  have hm : number x u v % b = (x w j).2.val := by
    rw [number,bank_cell hc,Nat.mul_add_mod,offset,hc]
    exact Nat.mod_eq_of_lt (Fin.isLt _)
  exact congrArg some (Prod.ext rfl (Prod.ext rfl (Fin.ext hm)))

theorem offset_eq (he : ∀ w i, cell u (tag u v) = some (w,i) → x w i = y w i) :
    number x u v = number y u v := by
  unfold number offset
  cases h : cell u (tag u v) with
  | none => rfl
  | some a => rcases a with ⟨w,j⟩; simp [he w j h]

/-- One logical lookup suffices even for an answer that includes the
return slot. It reads no cell at fixed links or at degree addresses. -/
theorem transport (hb : 0 < b) (h : (graph x).Adj u v)
    (he : (site hb u (number x u v)).bind (look x) =
      (site hb u (number x u v)).bind (look y)) :
    (graph y).Adj u v ∧ number x u v = number y u v ∧ number x v u = number y v u := by
  have hh (w : Row r) (j : Fin q) (hc : cell u (tag u v) = some (w,j)) :
      x w j = y w j := by
    rw [site_live hb h hc] at he
    simp only [Option.bind_some,look,peek,eq_self,↓reduceIte] at he
    split at he
    next hloc => exact Prod.ext (Option.some.inj he) hloc.symm
    next => contradiction
  exact ⟨keep_edge h hh,offset_eq hh,offset_eq (by rw [← cell_symm h]; exact hh)⟩

end PathPrinting.Hidden.Rail
