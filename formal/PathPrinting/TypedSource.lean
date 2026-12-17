module

public import PathPrinting.TypedAccess

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Spool
open Ten

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] {G : SimpleGraph V}
  {R : Rules} {g n : ℕ} {β α : ℝ} (q : Circuits R n) (S : Socket G I)
  (c : V → ℕ) (h : Public R g n β α) (s t : V) (K : ℕ) (M : ℝ) (x : Scratch R n)

/-- The boot allowance and fuel come from the caller. A private
verifier reads the original socket before filtering by the frames. -/
def startQueue (keys : Board.Control R) (m ticks : ℕ) :
    QueueCode (stock S c (box R n)) ((Option Bool × List V) × ℕ) :=
  let boot := Timer.Chip.start (chipDepth R n) (830*size n) m
  let step := sourceWith S c h s t S.neighbor (Channel.plug S c (box R n)) keys
  roll q (fun u => (step u).plan) m ticks none (boot.fire x) (boot.cost x)

def connected (keys : Board.Control R := Board.Control.standard R) :
    QueueCode (stock S c (box R n)) ((Option Bool × List V) × ℕ) :=
  startQueue q S c h s t x keys (timer R g n K M) (Script.fuel (2*(driver R g n).depth)+1)

theorem connected_control (keys : Board.Control R) :
    connected q S c h s t K M x keys = connected q S c h s t K M x := by
  rw [Board.Control.eq_standard keys]

theorem connected_eq {a : Fetch V I} (ha : Numbering G a S.slot) :
    connected q S c h s t K M x = typed q S c h s t a K M x := by
  rw [ha.neighbor]
  simp only [connected,startQueue,typed,sourceJob,Channel.align_neighbor]

end PathPrinting.Electrical.Spool
