module

public import PathPrinting.ArborTeam
public import PathPrinting.ArborGrounded

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n D : ℕ} {s t : Fin n} {α : ℝ} {hn : 2^(⌈α⌉₊+22) ≤ n}
    {hne : s ≠ t} {hD : D ≤ population n}

/-- Use the same word machine before choosing any graph or access
representation. The engine is fixed at this point too. Costs below are
the recorded tariffs, not bounds on the evaluation of `wordStep`. -/
structure WordSuite (hn : 2^(⌈α⌉₊+22) ≤ n) (R : Rig s t (precision α hn) D)
    (hne : s ≠ t) (hD : D ≤ population n) : Prop where
  console : R.console = wordConsole s t (precision α hn) D
  fields : R.console.State = SavedWord n ⌈α⌉₊ ∧
    HEq R.console.step (wordStep s t (precision α hn) D) ∧
    HEq R.console.enter (wordEnter s t (precision α hn) D)
  width : wordSpan n ⌈α⌉₊ ≤ stationWidth ⌈α⌉₊ * digits n
  base : ReflectedSuite hn R hne hD
  slots : ∀ {G : SimpleGraph (Fin n)}, G.IsAcyclic →
    ∀ (hr : G.Reachable s t), (∀ v, ports G v ≤ D) → ∀ P : Ports G (Nat.clog 2 D),
      Zeroed R hr hne hD (slotPrice n D) (1/(n:ℝ)^α)
        (Ingress.slots (naming n) _) (P.raw (indexLabel (naming n)))
  list : ∀ {G : SimpleGraph (Fin n)}, G.IsAcyclic →
    ∀ (hr : G.Reachable s t), (∀ v, ports G v ≤ D) → ∀ L : Lists G (Nat.clog 2 D),
      Zeroed R hr hne hD
        (fun j => logPrice n * Real.sqrt (2*(D:ℝ)) * Real.sqrt ((n:ℝ)*j)) (1/(n:ℝ)^α)
        (Ingress.neighbors (naming n) _) (L.raw (indexLabel (naming n)))
  matrix : ∀ h : D = population n, ∀ {G : SimpleGraph (Fin n)}, G.IsAcyclic →
    ∀ (hr : G.Reachable s t),
      Zeroed (h ▸ R : Rig s t (precision α hn) (population n)) hr hne le_rfl
        (fun j => logPrice n * Real.sqrt 2 * n * Real.sqrt j) (1/(n:ℝ)^α)
        (Ingress.bits (naming n) s) (matrixRaw G)

theorem ReflectedSuite.words {R : Rig s t (precision α hn) D} (v : ReflectedSuite hn R hne hD)
    (hc : R.console = wordConsole s t (precision α hn) D) : WordSuite hn R hne hD := by
  refine ⟨hc,?_,wordSpan_le s (precision α hn),v,
    fun hG hr hp P => (v.slots hG hr hp P).zero,
    fun hG hr hp L => (v.list hG hr hp L).zero,
    fun h {_} hG hr => (v.matrix h hG hr).zero⟩
  rw [hc]
  exact wordConsole_fields s t (precision α hn) D

theorem word_program (α : ℝ) (hn : 2^(⌈α⌉₊+22) ≤ n) (hne : s ≠ t)
    (hd : 0 < D) (hD : D ≤ population n) :
    ∃ R : Rig s t (precision α hn) D, WordSuite hn R hne hD := by
  obtain ⟨R,hc⟩ := word_rig s t (precision α hn) D
  have v : Serves hn R hne hD := by
    intro A _ _ r l B hA O G hG hr hp P ho
    exact (raw_program α hn hne hd (hD.trans_eq (Fintype.card_fin n)) B hA O hG hr hp ho).runs
      R hD B hA
  exact ⟨R,v.install.suite.protect.reflect.words hc⟩

end PathPrinting.Forest.Arbor
