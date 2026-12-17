module

public import PathPrinting.WholeLimit
public import PathPrinting.ShotDirect
public import PathPrinting.TimerBill

@[expose] public section
namespace PathPrinting.Electrical.Board.Tuning
open Ten

def slope (t : Tuning) (u : ℕ) : ℕ :=
  ⌈((u:ℚ)+820)/(2*(t.q/16)^2)⌉₊+1

def inverse (t : Tuning) := ⌈1/t.balance⌉₊
def frames (t : Tuning) (n : ℕ) := 2*(t.inverse*Nat.clog 2 (n+1))
def ticks (t : Tuning) (n : ℕ) := 3*2^(t.frames n)-1
def lines (t : Tuning) (n : ℕ) := 2*(t.inverse+1)*size n

def design (t : Tuning) (n : ℕ) : Timer.Chip.Design (t.lines n) (chipWidth n) :=
  Timer.Chip.compile _ (Nat.succ_pos _)

private theorem compile_cast {d e w : ℕ} (he : d = e) (hw : 0 < w) :
    cast (congrArg (fun z => Timer.Chip.Design z w) he) (Timer.Chip.compile d hw) =
      Timer.Chip.compile e hw := by
  subst e
  rfl

/-- Numerical data at the outer boundary, excluding the capacity and
distance caps. Store the frame count, not the exponentially larger fuel.
`Models.ticks` specifies the latter when the queue is started. -/
structure Dimensions where
  frames : ℕ
  lines : ℕ
  word : ℕ
  heights : ℕ
  maxIndex : ℕ
  clocks : ℕ
  precision : ℕ
  shots : ℕ
  count : ℕ
  keep : ℕ
  repeats : ℕ
  retries : ℕ
  deriving DecidableEq

def numbers (t : Tuning) (g u n : ℕ) : Dimensions :=
  let N := size n
  let b := t.slope u * N
  let j := Nat.clog 2 (2*n)
  ⟨t.frames n,t.lines n,830*N+1,j,4+j+g,128*N,128*N,N^200,b,keepRat b t.q,N^6,N^6⟩

noncomputable def installed (R : Rules) (g n : ℕ) : Dimensions :=
  let C := driver R g n
  let P := C.A.P
  let b := C.A.b
  ⟨2*C.depth,chipDepth R n,chipWidth n,P.levels,b.K,
    P.clocks,P.bits,P.shots,b.count,b.keep R,b.repeats,b.m⟩

namespace Models
variable {R : Rules} {t : Tuning} (h : t.Models R) {g n : ℕ} {β α : ℝ}
include h

theorem slope (u : ℕ) : t.slope u = Ten.slope R u := by
  rw [Tuning.slope,Ten.slope,ceilRat_cast]
  push_cast
  rw [h.quota]

theorem inverse : t.inverse = ⌈1/margin R.q R.γ⌉₊ := by
  rw [Tuning.inverse,ceilRat_cast]
  push_cast
  rw [h.balance]

theorem frames (g n : ℕ) : t.frames n = 2*(driver R g n).depth := by
  rw [Tuning.frames,h.inverse]
  rfl

theorem ticks (g n : ℕ) : t.ticks n = Script.fuel (2*(driver R g n).depth)+1 := by
  rw [Tuning.ticks,h.frames g,← Script.fuel_eq]
  omega

theorem lines (n : ℕ) : t.lines n = chipDepth R n := by
  rw [Tuning.lines,h.inverse]
  rfl

/-- Transport changes only the type of the timer arrays. The program
itself is compiled from the rational dimensions. -/
def circuit (n : ℕ) : Circuits R n :=
  cast (congrArg (fun z => Timer.Chip.Design z (chipWidth n)) (h.lines n)) (t.design n)

theorem circuit_eq (n : ℕ) : h.circuit n = circuits R n :=
  compile_cast (h.lines n) (Nat.succ_pos _)

theorem numbers (p : Public R g n β α) :
    t.numbers g R.confidence n = installed R g n := by
  have hb : t.slope R.confidence = R.batches := (h.slope _).trans p.slope_eq.symm
  simp only [Tuning.numbers,installed,h.frames g,h.lines,hb,keepRat_eq,h.quota]
  rfl

end Models
end PathPrinting.Electrical.Board.Tuning
