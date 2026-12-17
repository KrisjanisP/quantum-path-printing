module

public import PathPrinting.ArborModel

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n D r l : ℕ} {A : Type} [Fintype A] [DecidableEq A] {s t : Fin n}
  {G : SimpleGraph (Fin n)}

theorem precision (α : ℝ) (hn : 2^(⌈α⌉₊+22) ≤ n) : ⌈α⌉₊+22 ≤ digits n :=
  (ceil_exponent_bounds α (hn.trans_eq (Fintype.card_fin n).symm)).1

/-- The measured writer, its single-reading requests, the panel and pin
construction, and the clock thresholds are fixed by public data. A graph
and ports enter the proof through the specification of the raw oracle. -/
theorem raw_program (α : ℝ) (hn : 2^(⌈α⌉₊+22) ≤ n) (hne : s ≠ t)
    (hd : 0 < D) (hD : D ≤ n) (B : Adapter (Fin n) A (Nat.clog 2 D) r l)
    (hA : Fintype.card A ≤ 2^(2*digits n)) (O : A → Word r)
    (hG : G.IsAcyclic) (hr : G.Reachable s t) (hp : ∀ v, ports G v ≤ D)
    {P : Ports G (Nat.clog 2 D)} (ho : B.Supplies O P) :
    Works hr hne (precision α hn) D (slotPrice n D) (1/(n:ℝ)^α) B O := by
  have hN : population n = n := Fintype.card_fin n
  have he : 1/(population n:ℝ)^⌈α⌉₊ ≤ 1/(n:ℝ)^α := by
    rw [hN]
    exact (ceil_exponent_bounds α hn).2
  have h := works hG hr hne (precision α hn) hd (hD.trans_eq hN.symm) hp ho hA he
  rw [hN] at h
  exact h

theorem raw_slots (α : ℝ) (hn : 2^(⌈α⌉₊+22) ≤ n) (hne : s ≠ t)
    (hd : 0 < D) (hD : D ≤ n) (hG : G.IsAcyclic) (hr : G.Reachable s t)
    (hp : ∀ v, ports G v ≤ D) (P : Ports G (Nat.clog 2 D)) :
    Works hr hne (precision α hn) D (slotPrice n D) (1/(n:ℝ)^α)
      (.indexed (naming n) _) (P.raw (indexLabel (naming n))) := by
  rw [Adapter.indexed_eq]
  exact raw_program α hn hne hd hD _
    (request_width (Nat.le_pow_clog (by decide) _)
      (Nat.clog_mono_right 2 (hD.trans_eq (Fintype.card_fin n).symm)))
    _ hG hr hp (Adapter.direct_supplies _ P)

theorem raw_list (α : ℝ) (hn : 2^(⌈α⌉₊+22) ≤ n) (hne : s ≠ t)
    (hd : 0 < D) (hD : D ≤ n) (hG : G.IsAcyclic) (hr : G.Reachable s t)
    (hp : ∀ v, ports G v ≤ D) (L : Lists G (Nat.clog 2 D)) :
    Works hr hne (precision α hn) D
      (fun d => logPrice n * Real.sqrt (2*(D:ℝ)) * Real.sqrt ((n:ℝ)*d)) (1/(n:ℝ)^α)
      (.indexedList (naming n) _) (L.raw (indexLabel (naming n))) := by
  rw [Adapter.indexedList_eq,← funext (list_price n D)]
  exact raw_program α hn hne hd hD _
    (request_width (Nat.le_pow_clog (by decide) _)
      (Nat.clog_mono_right 2 (hD.trans_eq (Fintype.card_fin n).symm)))
    _ hG hr hp (Adapter.neighbors_supplies _ L)

theorem raw_matrix (α : ℝ) (hn : 2^(⌈α⌉₊+22) ≤ n) (hne : s ≠ t)
    (hG : G.IsAcyclic) (hr : G.Reachable s t) :
    Works hr hne (precision α hn) (population n)
      (fun d => logPrice n * Real.sqrt 2 * n * Real.sqrt d) (1/(n:ℝ)^α)
      (.indexedBit (naming n) s) (matrixRaw G) := by
  rw [Adapter.indexedBit_eq,← funext (matrix_price n),
    show slotPrice n n = slotPrice n (population n) by rw [population,Fintype.card_fin]]
  exact raw_program α hn hne (Fintype.card_pos_iff.mpr ⟨s⟩) (Fintype.card_fin n).le _
    (matrix_width (Nat.le_pow_clog (by decide) _)) _ hG hr (ports_le G)
    (Adapter.bit_supplies G _ s)

end PathPrinting.Forest.Arbor
