module

public import PathPrinting.ArborBoth

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical
open Selector (Pinout)

variable {n D : ℕ} {s t : Fin n} {α : ℝ} {hn : 2^(⌈α⌉₊+22) ≤ n}
    {hne : s ≠ t} {hD : D ≤ population n}

/-- The decoder and pinout for each convention depend only on public
numbers and terminals. The port order is used to specify the raw oracle. -/
structure Suite (hn : 2^(⌈α⌉₊+22) ≤ n) (R : Rig s t (precision α hn) D)
    (hne : s ≠ t) (hD : D ≤ population n) : Prop where
  installed : Installed hn R hne hD
  slots : ∀ {G : SimpleGraph (Fin n)}, G.IsAcyclic →
    ∀ (hr : G.Reachable s t), (∀ v, ports G v ≤ D) → ∀ P : Ports G (Nat.clog 2 D),
      FittedRig R hr hne hD (slotPrice n D) (1/(n:ℝ)^α)
        (Pinout.slots (naming n) _) (Chip.slots (naming n) _) (P.raw (indexLabel (naming n)))
  list : ∀ {G : SimpleGraph (Fin n)}, G.IsAcyclic →
    ∀ (hr : G.Reachable s t), (∀ v, ports G v ≤ D) → ∀ L : Lists G (Nat.clog 2 D),
      FittedRig R hr hne hD
        (fun j => logPrice n * Real.sqrt (2*(D:ℝ)) * Real.sqrt ((n:ℝ)*j)) (1/(n:ℝ)^α)
        (Pinout.neighbors (naming n) _) (Chip.neighbors (naming n) _) (L.raw (indexLabel (naming n)))
  matrix : ∀ h : D = population n, ∀ {G : SimpleGraph (Fin n)}, G.IsAcyclic →
    ∀ (hr : G.Reachable s t),
      FittedRig (h ▸ R : Rig s t (precision α hn) (population n)) hr hne le_rfl
        (fun j => logPrice n * Real.sqrt 2 * n * Real.sqrt j) (1/(n:ℝ)^α)
        (Pinout.bits (naming n) s) (Chip.bits (naming n) s) (matrixRaw G)

theorem Installed.suite {R : Rig s t (precision α hn) D} (v : Installed hn R hne hD) :
    Suite hn R hne hD := by
  refine ⟨v,fun hG hr hp P => (v.slots hG hr hp P).fit (Chip.slots_fit _ _),
    fun hG hr hp L => (v.list hG hr hp L).fit (Chip.neighbors_fit _ _),?_⟩
  intro h G hG hr
  subst D
  exact (v.matrix rfl hG hr).fit (Chip.bits_fit _ _)

theorem assembled_program (α : ℝ) (hn : 2^(⌈α⌉₊+22) ≤ n) (hne : s ≠ t)
    (hd : 0 < D) (hD : D ≤ population n) :
    ∃ R : Rig s t (precision α hn) D, Suite hn R hne hD := by
  obtain ⟨R,v⟩ := wired_program α hn hne hd hD
  exact ⟨R,v.suite⟩

end PathPrinting.Forest.Arbor
