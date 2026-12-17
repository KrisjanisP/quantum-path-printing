module

public import PathPrinting.ArborPanelLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical
open Selector (Pinout)

variable {n D : ℕ} {s t : Fin n} {α : ℝ} {hn : 2^(⌈α⌉₊+22) ≤ n}
    {hne : s ≠ t} {hD : D ≤ population n}

/-- Quantify over all three port conventions after choosing the console
and arithmetic. For matrices `D` is the full population. -/
structure Installed (hn : 2^(⌈α⌉₊+22) ≤ n) (R : Rig s t (precision α hn) D)
    (hne : s ≠ t) (hD : D ≤ population n) : Prop where
  serves : Serves hn R hne hD
  slots : ∀ {G : SimpleGraph (Fin n)}, G.IsAcyclic →
    ∀ (hr : G.Reachable s t), (∀ v, ports G v ≤ D) → ∀ P : Ports G (Nat.clog 2 D),
      Connected R hr hne hD (slotPrice n D) (1/(n:ℝ)^α)
        (Pinout.slots (naming n) _) (P.raw (indexLabel (naming n)))
  list : ∀ {G : SimpleGraph (Fin n)}, G.IsAcyclic →
    ∀ (hr : G.Reachable s t), (∀ v, ports G v ≤ D) → ∀ L : Lists G (Nat.clog 2 D),
      Connected R hr hne hD
        (fun j => logPrice n * Real.sqrt (2*(D:ℝ)) * Real.sqrt ((n:ℝ)*j)) (1/(n:ℝ)^α)
        (Pinout.neighbors (naming n) _) (L.raw (indexLabel (naming n)))
  matrix : ∀ h : D = population n, ∀ {G : SimpleGraph (Fin n)}, G.IsAcyclic →
    ∀ (hr : G.Reachable s t),
      Connected (h ▸ R : Rig s t (precision α hn) (population n)) hr hne le_rfl
        (fun j => logPrice n * Real.sqrt 2 * n * Real.sqrt j) (1/(n:ℝ)^α)
        (Pinout.bits (naming n) s) (matrixRaw G)

theorem Serves.install {R : Rig s t (precision α hn) D} (v : Serves hn R hne hD) :
    Installed hn R hne hD := by
  refine ⟨v,fun hG hr hp P => (v.slots hG hr hp P).connect _,
    fun hG hr hp L => (v.list hG hr hp L).connect _,?_⟩
  intro h G hG hr
  subst D
  exact (v.matrix hG hr).connect _

theorem wired_program (α : ℝ) (hn : 2^(⌈α⌉₊+22) ≤ n) (hne : s ≠ t)
    (hd : 0 < D) (hD : D ≤ population n) :
    ∃ R : Rig s t (precision α hn) D, Installed hn R hne hD := by
  obtain ⟨R,v⟩ := measured_program α hn hne hd hD
  exact ⟨R,v.install⟩

end PathPrinting.Forest.Arbor
