module

public import PathPrinting.ArborRowEngine
public import PathPrinting.ArborGateReady
public import PathPrinting.ArborWordSuite

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor

variable {n a D : ℕ} {s t : Fin n}

/-- Fix both pieces of code by name. No graph, presentation or oracle is
required to select either the word controller or the arithmetic family. -/
def indexedRig (s t : Fin n) (ha : a+22 ≤ digits n) (D : ℕ) : Rig s t ha D :=
  let C := wordConsole s t ha D
  ⟨C,Bits.immediate.indexed,numeric_turn (ha := ha) C,
    fun _ => Order.arithmetic ha _ _,dirty s t ha D⟩

theorem indexed_words (α : ℝ) (hn : 2^(⌈α⌉₊+22) ≤ n) (hne : s ≠ t)
    (hd : 0 < D) (hD : D ≤ population n) :
    WordSuite hn (indexedRig s t (precision α hn) D) hne hD := by
  let R := indexedRig s t (precision α hn) D
  have v : Serves hn R hne hD := by
    intro A _ _ r l B hA O G hG hr hp P ho
    exact (raw_program α hn hne hd (hD.trans_eq (Fintype.card_fin n)) B hA O hG hr hp ho).runs
      R hD B hA
  exact v.install.suite.protect.reflect.words rfl

end PathPrinting.Forest.Arbor
