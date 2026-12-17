module

public import PathPrinting.BallRecipe
public import PathPrinting.BallClicks
public import PathPrinting.BallWorkLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Physical

variable {V U : Type} [Fintype V] [LinearOrder V] {c : V → ℕ} {w : ℕ}
  {R : Routes V U c w} {O : U → Word w} {B : Bank V c}
  {P : Settings} {G : SimpleGraph V} {r b A : ℕ} {α : ℝ}

namespace Body
variable (T : Body P G B R O r b A α)

/-- In order: status and output, controlled powers, actual XOR calls for
neighbor searches. The outer debit includes reserved but unused work. -/
def record (k : ℕ) (z : Stream.Stack V) (m : ℕ) :=
  (P.meter G R O r).execute T.timed k z m

theorem record_law (k : ℕ) (z : Stream.Stack V) (m : ℕ) :
    (T.record k z m).send Prod.fst = (P.slotWriter B r G b A α).limited k z m := by
  rw [record,Observer.execute_law,T.execute_eq]

theorem record_bound (k : ℕ) (z : Stream.Stack V) (m : ℕ) :
    Observer.Covered (T.record k z m) m :=
  (P.meter G R O r).execute_bound _ T.fits k z m

end Body

namespace Settings

theorem repetitions_pos (P : Settings) (b A : ℕ) (α : ℝ) (N : ℕ)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) : 0 < P.repetitions b A α N δ := by
  have hc := P.calls_nonneg b A α
  have hp : 0 ≤ (P.heightCap N:ℝ)*(2*N*P.calls b A α) := by positivity
  unfold repetitions Confidence.repeats
  apply Nat.ceil_pos.mpr
  apply div_pos _ (by norm_num)
  apply neg_pos.mpr
  apply Real.log_neg (by positivity)
  exact (div_lt_one (by positivity)).mpr (by linarith)

def timer (P : Settings) (r b A : ℕ) (α : ℝ) (N K : ℕ) (M : ℝ) :=
  ⌈P.multiplier r b A α * P.price b α N K M⌉₊

end Settings
end PathPrinting.Balls
