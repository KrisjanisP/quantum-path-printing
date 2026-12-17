module

public import PathPrinting.ArborGateSuite
public import PathPrinting.ArborRowService

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical Physical.LocalBit

variable {n D : ℕ} {s t : Fin n} {α : ℝ} {hn : 2^(⌈α⌉₊+22) ≤ n}
    {hne : s ≠ t} {hD : D ≤ population n}

/-- A fixed console and measured comparison instrument for each of the
three supplied access formats. The reserve, cost and space statements
concern the recorded operations and named registers. -/
structure SerialSuite (hn : 2^(⌈α⌉₊+22) ≤ n) (R : Rig s t (precision α hn) D)
    (hne : s ≠ t) (hD : D ≤ population n) : Prop where
  gates : GateSuite hn R hne hD
  slots : ∀ {G : SimpleGraph (Fin n)}, G.IsAcyclic →
    ∀ (hr : G.Reachable s t), (∀ v, ports G v ≤ D) → ∀ P : Ports G (Nat.clog 2 D),
      Serial R hr hne hD (slotPrice n D) (1/(n:ℝ)^α)
        (slotHarness (naming n) _) (P.raw (indexLabel (naming n)))
  list : ∀ {G : SimpleGraph (Fin n)}, G.IsAcyclic →
    ∀ (hr : G.Reachable s t), (∀ v, ports G v ≤ D) → ∀ L : Lists G (Nat.clog 2 D),
      Serial R hr hne hD
        (fun j => logPrice n * Real.sqrt (2*(D:ℝ)) * Real.sqrt ((n:ℝ)*j)) (1/(n:ℝ)^α)
        (listHarness (naming n) _) (L.raw (indexLabel (naming n)))
  matrix : ∀ h : D = population n, ∀ {G : SimpleGraph (Fin n)}, G.IsAcyclic →
    ∀ (hr : G.Reachable s t),
      Serial (h ▸ R : Rig s t (precision α hn) (population n)) hr hne le_rfl
        (fun j => logPrice n * Real.sqrt 2 * n * Real.sqrt j) (1/(n:ℝ)^α)
        (matrixHarness (naming n) s) (matrixRaw G)

theorem serial_program (α : ℝ) (hn : 2^(⌈α⌉₊+22) ≤ n) (hne : s ≠ t)
    (hd : 0 < D) (hD : D ≤ population n) :
    SerialSuite hn (indexedRig s t (precision α hn) D) hne hD := by
  have v := gate_program α hn hne hd hD
  refine ⟨v,fun hG hr hp P => (v.slots hG hr hp P).serial v.arithmetic,
    fun hG hr hp L => (v.list hG hr hp L).serial v.arithmetic,?_⟩
  intro h G hG hr
  subst D
  exact (v.matrix rfl hG hr).serial v.arithmetic

end PathPrinting.Forest.Arbor
