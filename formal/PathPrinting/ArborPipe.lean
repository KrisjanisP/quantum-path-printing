module

public import PathPrinting.ArborFirst
public import PathPrinting.ArborScore
public import PathPrinting.ArborTerminal

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
variable {V : Type} [Fintype V] {a : ℕ} (b : Setup V) (G : SimpleGraph V) (c : V → ℕ)

def lower : (i : Call V a) → Micro b c a (Reply i)
  | .scale => scaleScanOp b c a
  | .draw => issue .draw
  | .root T z => rootScanOp b c T z
  | .edge u m x y => edgeOp b c u m x y
  | .estimate u => estimateOp b c u
  | .read u v => lookupOp b c u v
  | .tag u x y U B => tagOp b c u x y U B

theorem lower_eq (i : Call V a) : (lower b c i).serve (pay G) = respond b G c i := by
  cases i with
  | scale => exact scaleScan_eq b G c a
  | draw => exact draw_eq G
  | root T z => exact rootScan_eq b G c T z
  | edge u m x y => exact edgeOp_eq b G c u m x y
  | estimate u => exact estimateOp_eq b G c u
  | read u v => exact lookupOp_eq b G c u v
  | tag u x y U B => exact tagOp_eq b G c u x y U B

/-- Every step of the append-only writer, lowered all the way to
single readings, tape draws and debit reservations. -/
def driver (a : ℕ) (x : StreamState V a) : Micro b c (a+2) (Tick V (StreamState V a)) :=
  (program b a x).replaceCalls (lower b c)

theorem driver_eq (a : ℕ) (x : StreamState V a) :
    (driver b c a x).serve (pay G) = run b a G c x :=
  Dialogue.serve_replaceCalls (q := alphabet V (a+2)) (r := panel b c (a+2))
    (pay G) (lower b c) (respond b G c) (lower_eq b G c) (program b a x)

end PathPrinting.Forest.Arbor
