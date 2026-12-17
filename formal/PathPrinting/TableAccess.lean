module

public import PathPrinting.TableListPrice
public import PathPrinting.TableMatrixPrice
public import PathPrinting.TableBankPrice
public import PathPrinting.TableControllerBits
public import PathPrinting.TableRates
public import PathPrinting.TableNodeCode
public import PathPrinting.StreamModels

@[expose] public section
/-! Bounded stacks for the ball printer. Use `Balls.stacked_list`,
`Balls.stacked_matrix` or `Balls.stacked_bank`, then
`Settings.Printer.Delivers.reprice` to include counted table operations. -/

noncomputable section
namespace PathPrinting.Balls.Settings.Printer
open Physical Paid

/-- In both access specializations the caller may set K=N without
knowing the distance. The successful combined charge still uses d. -/
theorem Delivers.public_cap {V U : Type} [Fintype V] [LinearOrder V]
    {c : V → ℕ} {w r b A cap : ℕ} {α M price δ : ℝ} {G : SimpleGraph V} {s t : V}
    {R : Routes V U c w} {O : U → Word w} {B : Bank V c} {P : Settings}
    {E : P.Printer G B R O r b A α}
    (h : E.Delivers s t (Fintype.card V) M cap
      (G.dist s t ≤ Fintype.card V ∧ ∃ p : G.Walk s t, Promise p b A α) price δ) :
    let p := invoice (E.history s t (Fintype.card V) M)
    Bound p (fixed A + tariff b A α*cap) ∧
      ((∃ q : G.Walk s t, Promise q b A α) →
        Meets p (Forest.Printed G s t) (fixed A + tariff b A α*price) δ) := by
  intro p
  refine ⟨h.reprice.2.1,?_⟩
  rintro ⟨q,hq⟩
  exact h.reprice.2.2 ⟨(Forest.default_distance (G := G) (s := s) (t := t) ⟨q⟩).trans
    (Nat.sub_le _ _),q,hq⟩

end PathPrinting.Balls.Settings.Printer
