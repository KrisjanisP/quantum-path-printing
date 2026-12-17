module

public import PathPrinting.BallDemand
public import PathPrinting.NeighborNode

@[expose] public section
noncomputable section
namespace PathPrinting.Builds
open Balls

variable {P : Pricing} {V : Type} [LinearOrder V]

theorem queryGrid
    (hc : ∀ {X : Type} {n : ℕ} {p : Fin n → Paid X},
      (∀ i, Builds P (p i)) → Builds P (Paid.collect n p))
    {tail : V → V → Paid (List V)} (ht : ∀ x y, Builds P (tail x y))
    (X Y : Finset V) : Builds P (Balls.queryGrid tail X Y) := by
  unfold Balls.queryGrid
  exact (hc (fun i => ht _ _)).send _

variable {c : V → ℕ} {B : Bank V c} {r : ℕ}

theorem nodeSlots
    (hc : ∀ {X : Type} {n : ℕ} {p : Fin n → Paid X},
      (∀ i, Builds P (p i)) → Builds P (Paid.collect n p))
    (h : ∀ v f, Builds P (locate B r v f))
    {serve : Service V} (hs : ∀ x y, Builds P (serve x y))
    (b A : ℕ) (α : ℝ) (X Y : Finset V) :
    Builds P (Balls.nodeSlots B r b A α serve X Y) := by
  classical
  unfold Balls.nodeSlots
  split
  · apply (scan h A (fun _ => True) _ _).seq
    intro q
    cases q with
    | none => exact ret P _
    | some S =>
      dsimp only
      split
      · exact (queryGrid hc (fun u v => findTail h A u _ v) X Y).send _
      · exact (hs _ _).send _
  · exact ret P _

end PathPrinting.Builds
