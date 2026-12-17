module

public import PathPrinting.PortAlign

@[expose] public section
namespace PathPrinting.Electrical
open Forest

variable {n : ℕ} {I : Type} {D : SimpleGraph (Fin n)}

theorem direction_numbered (s : Contender D) :
    direction D s = if s.2 then sortedEnds s.1.val else (sortedEnds s.1.val).swap := by
  rw [← Search.net_numbered D s.1]
  rfl

namespace Contact

/-- Compare the two labels once. Keep each slot attached to its owner. -/
def arrange (z : Contact (Fin n) I) :=
  if z.1.1 ≤ z.2.1 then z else z.swap

def stamp (D : SimpleGraph (Fin n)) (z : Contact (Fin n) I) (h : D.Adj z.1.1 z.2.1) :
    Stamped D I := (⟨s(z.1.1,z.2.1),h⟩,(arrange z).1.2,(arrange z).2.2)

/-- The two branches use the outgoing slot of the selected source. -/
def output (z : Contact (Fin n) I) (b : Bool) : Arrow (Fin n) I :=
  let a := if b then arrange z else (arrange z).swap
  ⟨a.1.1,a.1.2,a.2.1⟩

theorem stamp_eq (z : Contact (Fin n) I) (h : D.Adj z.1.1 z.2.1) :
    stamp D z h = align D z h := by
  classical
  by_cases ho : z.1.1 ≤ z.2.1 <;>
    simp [stamp,align,Search.net,namedEnds_fin,arrange,ho,h.ne.symm]

theorem decode_numbered (o : Option (Contact (Fin n) I))
    (h : ∀ z, o = some z → D.Adj z.1.1 z.2.1) :
    o.pmap (stamp D) h = decode D o h := by
  cases o with
  | none => rfl
  | some z => exact congrArg some (stamp_eq z (h z rfl))

theorem output_eq (z : Contact (Fin n) I) (h : D.Adj z.1.1 z.2.1) (b : Bool) :
    output z b = Stamped.emit (Stamped.choose (align D z h) b) := by
  rw [← stamp_eq]
  cases b <;> by_cases ho : z.1.1 ≤ z.2.1 <;>
    simp [output,arrange,stamp,Stamped.emit,Stamped.choose,direction,points,
      Search.net,namedEnds_fin,ho]

theorem swap_eq (z : Contact (Fin n) I) (hne : z.1.1 ≠ z.2.1) :
    arrange z.swap = arrange z := by
  rcases lt_or_gt_of_ne hne with h|h
  · simp [arrange,h.le,not_le.mpr h]
  · simp [arrange,h.le,not_le.mpr h]

end Contact
end PathPrinting.Electrical
