module

public import PathPrinting.ArborCountDrive
public import PathPrinting.ArborCountTag
public import PathPrinting.ArborCountProbe
public import PathPrinting.ArborReturn

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Terminal

variable {V : Type} [Fintype V] {a : ℕ} (b : Setup V) (c : V → ℕ)

/-- Every empirical decision uses an integer tally. The conversion to
real empirical means is confined to the proof of equality below. -/
def countLower : (i : Call V a) → Micro b c a (Reply i)
  | .scale =>
    let N := Fintype.card V
    countScaleWith b c a (terminalCount (scaleCap N+1) (terminalIndex N) (N^a))
  | .draw => issue .draw
  | .root T z =>
    let N := Fintype.card V
    countRootWith b c T z (terminalCount 1 (terminalIndex N) (N^(a+2)))
  | .edge u m x y =>
    (countSearch b c u (some m) x y).post (fun z => z.bind Prod.snd)
  | .estimate u =>
    (countSearch b c u none u.x u.x).post fun z =>
      (z.map fun v => (base b c u).upper v.1).getD 0
  | .read u v =>
    countLookup b c u v (labelCount 1 (base b c u).K (names V) ((Fintype.card V)^(a+128)))
  | .tag u x y U B =>
    countTag b c u x y U B (tagCount (tags V a) (base b c u).K (names V)
      ((Fintype.card V)^(a+128)))

def countSchedule (a : ℕ) (x : StreamState V a) (m : ℕ) : Micro b c (a+2) (Turn V a) :=
  trim ((program b a x).replaceCalls (countLower b c)) m

theorem countLower_eq (i : Call V a) : countLower b c i = lower b c i := by
  cases i <;> simp only [countLower,lower,scaleScanOp,rootScanOp,edgeOp,estimateOp,lookupOp,tagOp,
    countScaleWith_eq,countRootWith_eq,countSearch_eq,countLookup_eq,countTag_eq]

theorem countSchedule_eq (a : ℕ) (x : StreamState V a) (m : ℕ) :
    countSchedule b c a x m = schedule b c a x m := by
  have he : countLower (a := a+2) b c = lower b c := funext (countLower_eq b c)
  rw [countSchedule,he]
  rfl

variable {b c}

theorem Station.counted (C : Station b c a) (fallback) (x : StreamState V a) (m : Balance V) :
    Dialogue.Instruction.unroll C.step fallback (codes V a) (C.enter x m) =
      countSchedule b c a x m.val := by
  rw [countSchedule_eq,C.exact_turn]

end PathPrinting.Forest.Arbor
