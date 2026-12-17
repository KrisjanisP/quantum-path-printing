module

public import PathPrinting.ArborPack

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n D : ℕ} {s t : Fin n} {α : ℝ} {hn : 2^(⌈α⌉₊+22) ≤ n}
    {hne : s ≠ t} {hD : D ≤ population n}

/-- Quantify over all graph and raw-oracle data after selecting the finite
station and the clock circuits. -/
def Serves (hn : 2^(⌈α⌉₊+22) ≤ n) (R : Rig s t (precision α hn) D) (hne : s ≠ t)
    (hD : D ≤ population n) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] {r l : ℕ}
    (B : Adapter (Fin n) A (Nat.clog 2 D) r l), Fintype.card A ≤ 2^(2*digits n) →
    ∀ (O : A → Word r) {G : SimpleGraph (Fin n)}, G.IsAcyclic →
    ∀ (hr : G.Reachable s t), (∀ v, ports G v ≤ D) →
    ∀ {P : Ports G (Nat.clog 2 D)}, B.Supplies O P →
      Runs R hr hne hD (slotPrice n D) (1/(n:ℝ)^α) B O

theorem measured_program (α : ℝ) (hn : 2^(⌈α⌉₊+22) ≤ n) (hne : s ≠ t)
    (hd : 0 < D) (hD : D ≤ population n) :
    ∃ R : Rig s t (precision α hn) D, Serves hn R hne hD := by
  obtain ⟨R⟩ := rig s t (precision α hn) D
  refine ⟨R,?_⟩
  intro A _ _ r l B hA O G hG hr hp P ho
  exact (raw_program α hn hne hd (hD.trans_eq (Fintype.card_fin n)) B hA O hG hr hp ho).runs
    R hD B hA

variable {R : Rig s t (precision α hn) D} {G : SimpleGraph (Fin n)}
    (hG : G.IsAcyclic) (hr : G.Reachable s t) (hp : ∀ v, ports G v ≤ D)

include hG hp in
theorem Serves.slots (v : Serves hn R hne hD) (P : Ports G (Nat.clog 2 D)) :
    Runs R hr hne hD (slotPrice n D) (1/(n:ℝ)^α)
      (.indexed (naming n) _) (P.raw (indexLabel (naming n))) := by
  rw [Adapter.indexed_eq]
  exact v _ (request_width (Nat.le_pow_clog (by decide) _) (Nat.clog_mono_right 2 hD))
    _ hG hr hp (Adapter.direct_supplies _ P)

include hG hp in
theorem Serves.list (v : Serves hn R hne hD) (L : Lists G (Nat.clog 2 D)) :
    Runs R hr hne hD
      (fun j => logPrice n * Real.sqrt (2*(D:ℝ)) * Real.sqrt ((n:ℝ)*j)) (1/(n:ℝ)^α)
      (.indexedList (naming n) _) (L.raw (indexLabel (naming n))) := by
  rw [Adapter.indexedList_eq,← funext (list_price n D)]
  exact v _ (request_width (Nat.le_pow_clog (by decide) _) (Nat.clog_mono_right 2 hD))
    _ hG hr hp (Adapter.neighbors_supplies _ L)

include hG in
theorem Serves.matrix {R : Rig s t (precision α hn) (population n)} (v : Serves hn R hne le_rfl) :
    Runs R hr hne le_rfl
      (fun j => logPrice n * Real.sqrt 2 * n * Real.sqrt j) (1/(n:ℝ)^α)
      (.indexedBit (naming n) s) (matrixRaw G) := by
  rw [Adapter.indexedBit_eq,← funext (matrix_price n),
    show slotPrice n n = slotPrice n (population n) by rw [population,Fintype.card_fin]]
  exact v _ (matrix_width (Nat.le_pow_clog (by decide) _)) _ hG hr (ports_le G)
    (Adapter.bit_supplies G _ s)

end PathPrinting.Forest.Arbor
