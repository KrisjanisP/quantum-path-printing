module

public import PathPrinting.BallFuel
public import PathPrinting.WriterExtend
public import PathPrinting.BallLedger

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Physical

variable {V U : Type} [Fintype V] [LinearOrder V] {c : V → ℕ} {w : ℕ}
  {R : Routes V U c w} {O : U → Word w} {B : Bank V c}
  {P : Settings} {G : SimpleGraph V} {r b A : ℕ} {α : ℝ}

/-- Two pending commands initially, and one last halt step. -/
def linearFuel (b : ℕ) (α : ℝ) (m : ℕ) := 2 + tickRate b α*m + 1

theorem Settings.linear_eq (P : Settings) (G : SimpleGraph V) (B : Bank V c)
    (hc : ∀ v, 0 < c v) (hr : 0 < r) (ha : 1 ≤ A)
    (b : ℕ) (α : ℝ) (s t : V) (m : ℕ) :
    let step := P.slotWriter B r G b A α
    step.limited (linearFuel b α m) (P.start s t) m =
      step.limited (P.fuel b α (Fintype.card V)) (P.start s t) m := by
  intro step
  let k := P.fuel b α (Fintype.card V)
  let l := linearFuel b α m
  have h : ∀ z ∈ (step.run k (P.start s t)).support, z.1.1 = true := by
    unfold step k
    rw [P.slotStream]
    intro z hz
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    rfl
  have hl : (P.start s t).length + tickRate b α*m < l := Nat.lt_succ_self _
  exact ((P.ranked G B hc hr ha b α).stable (P.start s t) m hl
    (hl.trans_le (le_max_right k l))).trans
      (Scribe.extend_limited h m (max k l) (le_max_left _ _)).symm

namespace Body
variable (T : Body P G B R O r b A α)

def run (s t : V) (K : ℕ) (M : ℝ) :=
  let m := P.timer r b A α (Fintype.card V) K M
  T.record (linearFuel b α m) (P.start s t) m

/-- No promise, distance bound or correctness of measured replies is
needed for the operational transfer, including runs stopped mid-table. -/
theorem ledger (hc : ∀ v, 0 < c v) (hr : 0 < r) (ha : 1 ≤ A)
    (s t : V) (K : ℕ) (M : ℝ) :
    Ledger (T.run s t K M) (P.slotLaw B r G b A α s t K M)
      (tickRate b α) (P.timer r b A α (Fintype.card V) K M) := by
  let m := P.timer r b A α (Fintype.card V) K M
  have he := T.record_law (linearFuel b α m) (P.start s t) m
  refine ⟨he.trans (P.linear_eq G B hc hr ha b α s t m),T.record_bound _ _ _,?_⟩
  intro z hz
  have hs : (z.1.1,z.2) ∈ ((P.slotWriter B r G b A α).limited
      (linearFuel b α m) (P.start s t) m).support := by
    rw [← he]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
  exact (P.ranked G B hc hr ha b α).length _ _ _ _ hs

end Body
end PathPrinting.Balls
