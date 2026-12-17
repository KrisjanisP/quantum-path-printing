module

public import PathPrinting.RunModel

@[expose] public section
noncomputable section
namespace PathPrinting.Forest
open Physical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {s t : Fin n}

/-- For a fixed numbered forest the program is chosen before the port
ordering, and its reading words before the raw adapter and oracle. -/
theorem numbered_program (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ n) (hp : ∀ v, ports G v ≤ D)
    (α : ℝ) (hn : 2^(⌈α⌉₊ + 22) ≤ n) :
    NumberedProgram hr ⌈α⌉₊ D (slotPrice n D) (1/(n:ℝ)^α) := by
  have hD' : D ≤ Fintype.card (Fin n) := hD.trans_eq (Fintype.card_fin n).symm
  obtain ⟨ha,he⟩ := ceil_exponent_bounds α (hn.trans_eq (Fintype.card_fin n).symm)
  have h := (physical_slots hG hr hne D hd hD' hp _ ha).numbered hd hD' ha he
  simpa only [Fintype.card_fin] using h

theorem numbered_slots (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ n) (hp : ∀ v, ports G v ≤ D)
    (α : ℝ) (hn : 2^(⌈α⌉₊ + 22) ≤ n) (S : Ports G (Nat.clog 2 D)) :
    NumberedSlots hr ⌈α⌉₊ D (slotPrice n D) (1/(n:ℝ)^α) S
      (.indexed (naming n) _) (S.raw (indexLabel (naming n))) := by
  rw [Adapter.indexed_eq]
  exact (numbered_program hG hr hne D hd hD hp α hn).plug
    (Adapter.direct_supplies _ S)
    (request_width (Nat.le_pow_clog (by decide) _)
      (Nat.clog_mono_right 2 (hD.trans_eq (Fintype.card_fin n).symm)))

theorem numbered_list (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ n) (hp : ∀ v, ports G v ≤ D)
    (α : ℝ) (hn : 2^(⌈α⌉₊ + 22) ≤ n) (L : Lists G (Nat.clog 2 D)) :
    NumberedSlots hr ⌈α⌉₊ D
      (fun d => logPrice n * Real.sqrt (2*(D:ℝ)) * Real.sqrt ((n:ℝ)*d)) (1/(n:ℝ)^α)
      L.ports (.indexedList (naming n) _) (L.raw (indexLabel (naming n))) := by
  rw [Adapter.indexedList_eq,← funext (list_price n D)]
  exact (numbered_program hG hr hne D hd hD hp α hn).plug
    (Adapter.neighbors_supplies _ L)
    (request_width (Nat.le_pow_clog (by decide) _)
      (Nat.clog_mono_right 2 (hD.trans_eq (Fintype.card_fin n).symm)))

theorem numbered_matrix (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (α : ℝ) (hn : 2^(⌈α⌉₊ + 22) ≤ n) :
    NumberedSlots hr ⌈α⌉₊ (Fintype.card (Fin n))
      (fun d => logPrice n * Real.sqrt 2 * n * Real.sqrt d) (1/(n:ℝ)^α)
      (matrix G (Fin.castLEEmb (naming n))) (.indexedBit (naming n) s) (matrixRaw G) := by
  rw [Adapter.indexedBit_eq,← funext (matrix_price n)]
  have h := numbered_program hG hr hne (Fintype.card (Fin n))
    (Fintype.card_pos_iff.mpr ⟨s⟩) (by simp) (ports_le G) α hn
  rw [show slotPrice n n = slotPrice n (Fintype.card (Fin n)) by simp]
  exact h.plug (Adapter.bit_supplies G _ s) (matrix_width (Nat.le_pow_clog (by decide) _))

end PathPrinting.Forest
