module

public import PathPrinting.PassResult

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Meter

open SimpleGraph
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  (D : Meter Q r L)

/-- The suffix law never receives the earlier output. `attach` records
the writes of this step before those of the suffix. Failed checks and
fuel exhaustion terminate the pass without accepting. -/
def play (lim : Limits) (B : ℕ) (write : Bool) :
    ℕ → Q.Control r L → ℕ → Paid (Report V)
  | 0, _, _ => Paid.ret (false,[])
  | fuel+1, x, n => by
    classical
    exact if x.Fits lim then
      Paid.seq (D.guard B write x n) fun response =>
        match response with
        | none => Paid.ret (stopped B x n)
        | some (y,m,head) => Paid.send (play lim B write fuel y m) (attach head)
    else Paid.ret (false,[])

theorem play_cap (lim : Limits) (B : ℕ) (write : Bool) (fuel : ℕ) (x : Q.Control r L) (n : ℕ) :
    Paid.Bound (D.play lim B write fuel x n) (fuel*D.stepCap) := by
  induction fuel generalizing x n with
  | zero => exact Paid.ret_bound _ _
  | succ fuel ih =>
    rw [play,Nat.succ_mul,Nat.add_comm]
    split
    · apply (D.guard_cap B write x n).seq
      rintro (_|⟨y,m,head⟩)
      · exact Paid.ret_bound _ _
      · exact (ih y m).send (attach head)
    · exact Paid.ret_bound _ _

def run (T a : ℕ) (write : Bool) : Paid (Report V) :=
  let B := Q.N^12*T
  D.play (memory (Fintype.card V) a) B write (2*B+1) (Q.start r L) 0

def runCap (T : ℕ) := (2*(Q.N^12*T)+1)*D.stepCap

theorem run_cap (T a : ℕ) (write : Bool) : Paid.Bound (D.run T a write) (D.runCap T) :=
  D.play_cap _ _ _ _ _ _

end PathPrinting.Forest.CutPlan.Meter
