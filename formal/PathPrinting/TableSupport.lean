module

public import PathPrinting.TableRun
public import PathPrinting.TableNodes
public import PathPrinting.BallFuelLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Physical

variable {V U : Type} [Fintype V] [LinearOrder V] {c : V → ℕ} {w : ℕ}
  {R : Routes V U c w} {O : U → Word w} {B : Bank V c} {r b A : ℕ} {α : ℝ}

/-- Machine fuel for one whole print, across all recomputations. -/
def cycleFuel (b : ℕ) (α : ℝ) (d : ℕ) := 3 * linearFuel b α d + 4*d

theorem cycleFuel_eq (b : ℕ) (α : ℝ) (d : ℕ) :
    cycleFuel b α d = 9 + (3*tickRate b α + 4)*d := by
  unfold cycleFuel linearFuel
  ring

namespace Settings
variable (P : Settings) (G : SimpleGraph V)

abbrev Printer (B : Bank V c) (R : Routes V U c w) (O : U → Word w)
    (r b A : ℕ) (α : ℝ) :=
  Table.Engine (P.allowed G R O r) (P.askSlots B r G b A α)

theorem printer (h : Routes.Supplies R O B) (r b A : ℕ) (α : ℝ) :
    Nonempty (P.Printer G B R O r b A α) := by
  have he := P.askSlots_builds G r h b A α
  unfold Builds at he
  choose code hc using he
  exact ⟨⟨code,hc⟩⟩

abbrev console (B : Bank V c) (r b A : ℕ) (α : ℝ) :=
  Table.tick (P.askSlots B r G b A α) A (baseRadius b α) (P.heightCap (Fintype.card V))

def initial (P : Settings) (b A : ℕ) (α : ℝ) (s t : V) :=
  Table.idle A (baseRadius b α) (P.heightCap (Fintype.card V)) (P.start s t)

theorem console_eq (B : Bank V c) (hc : ∀ v, 0 < c v) (hr : 0 < r) (ha : 1 ≤ A)
    (b : ℕ) (α : ℝ) (s t : V) (d : ℕ) :
    (P.console G B r b A α).limited (cycleFuel b α d) (P.initial b A α s t) d =
      (P.slotWriter B r G b A α).limited (linearFuel b α d) (P.start s t) d :=
  Table.tick_law (P.ask_safe G B r b A α) (P.ask_productive G B hc hr ha b α)
    ha (nodeSlots_leafBound _ _ _ _ _ _ _) (P.ranked G B hc hr ha b α)
    (Stream.Plan.initial _ _ _ _) (Nat.lt_succ_self _) le_rfl

end Settings
end PathPrinting.Balls
