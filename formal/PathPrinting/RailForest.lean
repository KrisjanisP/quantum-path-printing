module

public import PathPrinting.RailEdges
public import PathPrinting.RailMark
public import PathPrinting.RailParent
public import PathPrinting.RailRank

@[expose] public section
namespace PathPrinting.Hidden.Rail
open Parity SimpleGraph Forest

variable {r q b n : ℕ} {x : Board r q b} {w : Row r}

/-- In a promised table the attachment at the far end of the unique
even row is the only link crossing between the two side forests. -/
theorem acyclic (hx : Full x w) : (graph (n := n) x).IsAcyclic := by
  apply bridge_forest _ (height x) (side x) (hub true (leaf w)) (rail w (endAt q true) 0)
  · rw [end_side hx]
    simp [hub,side]
  · intro u v h he
    rcases adj.mp h with h | h
    · exact Or.inl (across hx h he)
    · exact Or.inr (across hx h he.symm).symm
  · exact fun _ _ h he => (descent h he).1
  · intro u v z hv hz sv sz lv lz
    exact tag_inj hv hz (((descent hv sv).2 lv).trans ((descent hz sz).2 lz).symm)

theorem degree_eq (x : Board r q b) (u : Point r q n) :
    ports (graph x) u = count b u := by
  classical
  rw [ports_eq_degree,← card_neighborSet_eq_degree]
  exact Fintype.card_congr (Equiv.ofBijective
    (fun v : (graph x).neighborSet u => dir v.property)
    ⟨fun v z he => Subtype.ext (tag_inj v.property z.property
      (congrArg (fun d : ↥(directions b u) => d.val.val) he)),dir_onto x u⟩)

theorem degree_le (b : ℕ) (u : Point r q n) : count b u ≤ 3 := by
  apply (count_le b u).trans
  cases u <;> simp [widthAt]

end PathPrinting.Hidden.Rail
