module

public import PathPrinting.ArborGatePins
public import PathPrinting.ArborGateRow

@[expose] public section
namespace PathPrinting.Physical.LocalBit
open Forest

set_option synthInstance.maxSize 512

variable {r n : ℕ}

abbrev CheckRail (r : ℕ) := SkipRail r ⊕ Rail (r+1)
abbrev MarkRail (r : ℕ) := RowRail r ⊕ RowRail r ⊕ CheckRail r

def checkBank (r : ℕ) : Beacon.Checks r ≃ Bits (CheckRail r) := join (skipBank r) (rail _)

def checkGate : Beacon.Check r → Gate (Fin r) (CheckRail r)
  | .avoid g => (skipGate g).mount (left _ _ _)
  | .limit g => (wide g).mount (right _ _ _)

theorem check_act (x : Fin (2^r)) (g : Beacon.Check r) (z : Beacon.Checks r) :
    (checkGate g).act (binaryWord x) (checkBank r z) = checkBank r (g.act x z) := by
  obtain ⟨a,b⟩ := z
  cases g with
  | avoid g =>
    exact ((left_fits (binaryWord x) (rail _ b)).act (skipGate g) (skipBank _ a)).trans
      (congrArg (fun w => glue w (rail _ b)) (skip_act x g a))
  | limit g =>
    exact ((right_fits (binaryWord x) (skipBank _ a)).act (wide g) (rail _ b)).trans
      (congrArg (glue (skipBank _ a)) (wide_act x g b))

def markBank (r : ℕ) : Beacon.Store r ≃ Bits (MarkRail r) :=
  join (rowBank r) (join (rowBank r) (checkBank r))

def markGate : Beacon.Gate (Direction.width n) → Gate (Fin (Nat.clog 2 n)) (MarkRail (Direction.width n))
  | .high g => ((rowGate g).mount (feed _ (idSrc n))).mount (left _ _ _)
  | .low g => (((rowGate g).mount (feed _ (idSrc n))).mount (left _ _ _)).mount (right _ _ _)
  | .check g => (((checkGate g).mount (feed _ (idSrc n))).mount (right _ _ _)).mount (right _ _ _)

theorem mark_act (x : IdWord n) (g : Beacon.Gate (Direction.width n))
    (z : Beacon.Store (Direction.width n)) :
    (markGate (n := n) g).act (binaryWord x) (markBank _ z) =
      markBank _ (g.act (Beacon.taps n x) z) := by
  let v := binaryWord x
  have hr (q : Screen.Row (Direction.width n)) (u : Screen.RowStore (Direction.width n) × Bool) :
      ((rowGate q).mount (feed _ (idSrc n))).act v (rowBank _ u) =
        rowBank _ (q.act (vertexInput n x) u) := by
    have h := feed_fits (J := RowRail (Direction.width n)) (idSrc n)
      (hashWord (vertexInput n x)) v (fun i => (vertexInput_bit n x i).symm)
    exact (h.act (rowGate q) (rowBank _ u)).trans (row_act _ _ _)
  have hc (q : Beacon.Check (Direction.width n)) (u : Beacon.Checks (Direction.width n)) :
      ((checkGate q).mount (feed _ (idSrc n))).act v (checkBank _ u) =
        checkBank _ (q.act (Beacon.extend n x) u) := by
    have h := feed_fits (J := CheckRail (Direction.width n)) (idSrc n)
      (binaryWord (Beacon.extend n x)) v (fun i => (extend_bit n x i).symm)
    exact (h.act (checkGate q) (checkBank _ u)).trans (check_act _ _ _)
  obtain ⟨a,b,c⟩ := z
  let A := rowBank _ a
  let B := rowBank _ b
  let C := checkBank _ c
  cases g with
  | high g =>
    exact ((left_fits v (glue B C)).act ((rowGate g).mount (feed _ (idSrc n))) A).trans
      (congrArg (fun w => glue w (glue B C)) (hr g a))
  | low g =>
    let t := (rowGate g).mount (feed _ (idSrc n))
    have h := ((left_fits v C).act t B).trans (congrArg (fun w => glue w C) (hr g b))
    exact ((right_fits v A).act (t.mount (left _ _ _)) (glue B C)).trans (congrArg (glue A) h)
  | check g =>
    let t := (checkGate g).mount (feed _ (idSrc n))
    have h := ((right_fits v B).act t C).trans (congrArg (glue B) (hc g c))
    exact ((right_fits v A).act (t.mount (right _ _ _)) (glue B C)).trans (congrArg (glue A) h)

/-- Two row bits, two skip bits and the upper bound. Only the table
depends on the marking mode. -/
def markFlag (I : Type) (p : Beacon.Plan r) : Probe I (MarkRail r) where
  tap := ![.work (.inl (.inr (.inr ()))),.work (.inr (.inl (.inr (.inr ())))),
    .work (.inr (.inr (.inl (.inl (.inr ()))))),
    .work (.inr (.inr (.inl (.inr (.inr ()))))),
    .work (.inr (.inr (.inr (.inr ()))))]
  table y := p.combine (y 0) (y 1) (y 2 || !y 3) (y 4)

def markCircuit (n : ℕ) (f : TagFields n) (w : ℕ) :
    Circuit (Halo.targets n f w) binaryWord (markBank (Direction.width n)) where
  gate := markGate (n := n)
  flag := markFlag _ (Beacon.plan n f)
  acts := mark_act
  reads _ _ := rfl

theorem mark_length (n : ℕ) (f : TagFields n) (w : ℕ) :
    let r := Direction.width n
    (markCircuit n f w).code.length ≤ 4*Hash.probeCost r + 12*r+19 := by
  intro r
  rw [Circuit.length,Halo.Test.cost_eq]
  have h := (Beacon.plan n f).gates_length w
  simp only [Halo.targets,r]
  omega

end PathPrinting.Physical.LocalBit
