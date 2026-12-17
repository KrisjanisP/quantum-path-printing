module

public import PathPrinting.RaceBound
public import PathPrinting.ShotTables
public import PathPrinting.ShotRoom

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Ten Spool Board
open scoped GraphFlow

/-- Overcount by keeping both ranking tables and the voting panel
simultaneously. K is the measured scale exponent, not a distance cap. -/
abbrev Tables {V : Type} (D : SimpleGraph V) (I : Type) (R : Rules) (g n K : ℕ) :=
  let A := (driver R g n).A
  let b := A.batch K
  Ranking D I b.count b.K × Ranking D I b.count A.P.shots × Voters D I b.count b.K

def tableBits (R : Rules) (n : ℕ) :=
  let N := size n
  R.batches*N*(424*N+5) + 29*N + 2

def boundaryFactor (R : Rules) :=
  25805 + 4976*frameFactor R + 2*(frameFactor R)^2 + 429*R.batches

set_option synthInstance.maxSize 1024 in
def testStates (n : ℕ) :=
  let N := size n
  Fintype.card (TestBank (N^200) (5*N) (N^6))

variable {V I : Type} [Fintype V] [Fintype I] {R : Rules} {g n : ℕ} {β α : ℝ}

theorem boundary_bits (R : Rules) (n : ℕ) :
    suspendedBits R n + tableBits R n ≤ boundaryFactor R * size n ^ 2 := by
  have hN : 1 ≤ size n := Nat.one_le_pow _ _ (by decide)
  have h2 : size n ≤ size n ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hN
  have ht := Nat.mul_le_mul_left (25767+20*frameFactor R+5*R.batches) h2
  simp only [suspendedBits,serialBits,outerBits,startup,Timer.Chip.lineSize,Timer.Chip.slots,
    chipDepth,chipWidth,box,tableBits,boundaryFactor]
  linarith only [ht,hN.trans h2]

namespace Ten.Public
variable (h : Public R g n β α) (hn : Fintype.card V = n) (hi : Fintype.card I ≤ 2^size n)
include h hn hi

theorem tables (D : SimpleGraph V) {K : ℕ} (hk : K ≤ (driver R g n).A.b.K) :
    Fintype.card (Tables D I R g n K) ≤ 2^tableBits R n := by
  have hv : Fintype.card V ≤ 2^size n := hn.le.trans h.window.size
  have ht : mainK n g ≤ 2*size n := by exact_mod_cast h.window.ceiling
  have hK : K ≤ 5*size n := (hk.trans ht).trans (by omega)
  have hb := h.batch_bound
  have hl := ranking_bits D hv hi hb (Or.inl hK)
  have hr := ranking_bits D hv hi hb (Or.inr (le_refl (size n^200)))
  have hp := voters_card D hv hi (R.batches*size n) K
  apply (card_prod hl (card_prod hr hp)).trans
  apply Nat.pow_le_pow_right (by decide)
  unfold tableBits
  dsimp only
  linarith only [hK]

/-- This is a joint storage bound for the writer snapshots and the
named tables. It does not bound scratch used to compute their entries. -/
theorem boundary_space (D : SimpleGraph V) {K : ℕ} (hk : K ≤ (driver R g n).A.b.K) :
    Fintype.card (Suspended V I R g n) * Fintype.card (Tables D I R g n K) ≤
      2^(boundaryFactor R * size n ^ 2) := by
  apply (Nat.mul_le_mul (h.suspended_space hn hi) (h.tables hn hi D hk)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (boundary_bits R n)

/-- Include a single public switch table indexed by the bypass scale.
There is no factor for the number of possible clocks or endpoint pairs. -/
theorem named_space (D : SimpleGraph V) {K : ℕ} (hk : K ≤ (driver R g n).A.b.K) :
    Fintype.card (Suspended V I R g n) * Fintype.card (Tables D I R g n K) * testStates n ≤
      2^((boundaryFactor R+66322) * size n ^ 2) := by
  rw [Nat.add_mul,pow_add]
  exact Nat.mul_le_mul (h.boundary_space hn hi D hk)
    (testBank_room (Nat.one_le_pow _ _ (by decide)))

end Ten.Public
end PathPrinting.Electrical
