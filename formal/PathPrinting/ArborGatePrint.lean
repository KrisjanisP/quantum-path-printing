module

public import PathPrinting.ArborGateDoor
public import PathPrinting.ArborGateRead

@[expose] public section
namespace PathPrinting.Physical.LocalBit.Harness
open Forest Ingress

variable {N a n p r l k d : ℕ} {M Z A T : Type} [DecidableEq M]
  {h : n ≤ 2^Nat.clog 2 N} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout (Nat.clog 2 N) B} {C : Chip h B T Z}
  {L : Leads P C} (H : Harness L M) (hu : 0 < Nat.clog 2 N)
  (f : CutFields N (a+5) k) (s : Fin n)
  (J : Panel n (Nat.clog 2 N) p d) (W : Word (Nat.clog 2 N+p) → Word r)

def reportPair : Reader.Counts × (Word d → Option (Sym2 (Fin n))) :=
  let F := Screen.guard hu f
  (Deck.fee (H.readDeck hu f s J) + (0,readReserve n (Nat.clog 2 N) p J),fun x =>
    let z := H.lastRead hu f s J W true (ready d r l (x,zero d),zeroSocket C F J)
    readPair h p J x z.1.1.2)

theorem reportPair_eq : H.reportPair hu f s J W = H.bitIndicate hu f s J W := by
  simp only [reportPair,readReserve_eq,readPair_eq,bitIndicate]

end PathPrinting.Physical.LocalBit.Harness

namespace PathPrinting.Forest.Arbor.Front
open Physical Physical.LocalBit

variable {n p r l : ℕ} {X : Type} (R : Front n p)

def serialReport (b k : ℕ) (post : Option (Sym2 (Fin n)) → X) (null : X)
    (read : Word R.span → Option (Sym2 (Fin n))) (y : R.Floor b k r l) : X :=
  let z := (y.2.2.1,y.2.2.2.1.1)
  if blankCheck z then post (read y.2.2.2.2.1.1) else null

theorem serialReport_eq (b k : ℕ) (post : Option (Sym2 (Fin n)) → X) (null : X)
    (read : Word R.span → Option (Sym2 (Fin n))) :
    R.serialReport b k post null read = (R.report b k post null read : R.Floor b k r l → X) := by
  funext y
  rw [serialReport,blankCheck_eq]
  rfl

end PathPrinting.Forest.Arbor.Front
