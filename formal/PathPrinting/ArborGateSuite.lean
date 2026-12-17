module

public import PathPrinting.ArborGateMeter
public import PathPrinting.ArborRowRig

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical Physical.LocalBit

variable {n D : ℕ} {s t : Fin n} {α : ℝ} {hn : 2^(⌈α⌉₊+22) ≤ n}
    {hne : s ≠ t} {hD : D ≤ population n}

/-- Specify the bit programs as well as the shared controller and
arithmetic family. Prices refer to the instrumented reader and station. -/
structure GateSuite (hn : 2^(⌈α⌉₊+22) ≤ n) (R : Rig s t (precision α hn) D)
    (hne : s ≠ t) (hD : D ≤ population n) : Prop where
  words : WordSuite hn R hne hD
  arithmetic : R.engine = Bits.immediate.indexed
  slots : ∀ {G : SimpleGraph (Fin n)}, G.IsAcyclic →
    ∀ (hr : G.Reachable s t), (∀ v, ports G v ≤ D) → ∀ P : Ports G (Nat.clog 2 D),
      Mounted R hr hne hD (slotPrice n D) (1/(n:ℝ)^α)
        (slotHarness (naming n) _) (P.raw (indexLabel (naming n)))
  list : ∀ {G : SimpleGraph (Fin n)}, G.IsAcyclic →
    ∀ (hr : G.Reachable s t), (∀ v, ports G v ≤ D) → ∀ L : Lists G (Nat.clog 2 D),
      Mounted R hr hne hD
        (fun j => logPrice n * Real.sqrt (2*(D:ℝ)) * Real.sqrt ((n:ℝ)*j)) (1/(n:ℝ)^α)
        (listHarness (naming n) _) (L.raw (indexLabel (naming n)))
  matrix : ∀ h : D = population n, ∀ {G : SimpleGraph (Fin n)}, G.IsAcyclic →
    ∀ (hr : G.Reachable s t),
      Mounted (h ▸ R : Rig s t (precision α hn) (population n)) hr hne le_rfl
        (fun j => logPrice n * Real.sqrt 2 * n * Real.sqrt j) (1/(n:ℝ)^α)
        (matrixHarness (naming n) s) (matrixRaw G)

theorem gate_program (α : ℝ) (hn : 2^(⌈α⌉₊+22) ≤ n) (hne : s ≠ t)
    (hd : 0 < D) (hD : D ≤ population n) :
    GateSuite hn (indexedRig s t (precision α hn) D) hne hD := by
  have v := indexed_words α hn hne hd hD
  exact ⟨v,rfl,fun hG hr hp P => (v.slots hG hr hp P).mount _,
    fun hG hr hp L => (v.list hG hr hp L).mount _,
    fun h {_} hG hr => (v.matrix h hG hr).mount _⟩

end PathPrinting.Forest.Arbor
