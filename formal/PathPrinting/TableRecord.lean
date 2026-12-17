module

public import PathPrinting.WriterAmortize
public import PathPrinting.TableStorage

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Physical Paid

variable {V U : Type} [Fintype V] [LinearOrder V] {c : V → ℕ} {w : ℕ}
  {R : Routes V U c w} {O : U → Word w} {B : Bank V c} {r b A : ℕ} {α : ℝ}
  {P : Settings} {G : SimpleGraph V}

namespace Settings.Printer
variable (E : P.Printer G B R O r b A α)

/-- Status, append-only stream, controlled powers and raw neighborhood
XORs, then actual cycles and counted table work, finally the debit. -/
def history (s t : V) (K : ℕ) (M : ℝ) :=
  let N := Fintype.card V
  let d := P.timer r b A α N K M
  (P.meter G R O r).tally (E.timed A (baseRadius b α) (P.heightCap N))
    (fun z => (E.cycle z).2) (cycleFuel b α d) (P.initial b A α s t) d

theorem project (s t : V) (K : ℕ) (M : ℝ) :
    let d := P.timer r b A α (Fintype.card V) K M
    ((E.history s t K M).send Prod.fst).send Prod.fst =
      (P.console G B r b A α).limited (cycleFuel b α d) (P.initial b A α s t) d := by
  intro d
  unfold history
  dsimp only
  rw [Observer.tally_law,Observer.execute_law,E.execute_eq]

theorem ledger (hc : ∀ v, 0 < c v) (hr : 0 < r) (ha : 1 ≤ A)
    (s t : V) (K : ℕ) (M : ℝ) :
    Ledger ((E.history s t K M).send Prod.fst) (P.slotLaw B r G b A α s t K M)
      (tickRate b α) (P.timer r b A α (Fintype.card V) K M) := by
  let d := P.timer r b A α (Fintype.card V) K M
  have he := E.project s t K M
  dsimp only at he
  rw [P.console_eq G B hc hr ha] at he
  refine ⟨he.trans (P.linear_eq G B hc hr ha b α s t d),?_,?_⟩
  · unfold history
    dsimp only
    rw [Observer.tally_law]
    exact Observer.execute_bound _ _ E.fits _ _ _
  · intro z hz
    have hs : (z.1.1,z.2) ∈ ((P.slotWriter B r G b A α).limited
        (linearFuel b α d) (P.start s t) d).support := by
      rw [← he]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
    exact (P.ranked G B hc hr ha b α).length _ _ _ _ hs

theorem counts (hc : ∀ v, 0 < c v) (hr : 0 < r) (ha : 1 ≤ A)
    (s t : V) (K : ℕ) (M : ℝ) :
    ∀ z ∈ (E.history s t K M).support,
      z.1.2.1 ≤ cycleFuel b α z.2 ∧ z.1.2.2 ≤ z.1.2.1 * Table.scanRate A := by
  intro z hz
  let d := P.timer r b A α (Fintype.card V) K M
  let f := E.timed A (baseRadius b α) (P.heightCap (Fintype.card V))
  let cost := fun x : Table.Work V A (baseRadius b α) (P.heightCap (Fintype.card V)) =>
    (E.cycle x).2
  let D := P.meter G R O r
  exact ⟨D.tally_amortized (t := f) cost E.timed_law _ (cycleFuel b α)
      (P.console_halts G B hc hr ha b α s t) (cycleFuel b α d) d z hz,
    (D.tally_bound f cost E.cycle_bound (cycleFuel b α d) (P.initial b A α s t) d z hz).2⟩

end Settings.Printer
end PathPrinting.Balls
