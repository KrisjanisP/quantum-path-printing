module

public import PathPrinting.PaySelect
public import PathPrinting.InstallReady

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten
open Dial

theorem Public.units_with_calls {R : Rules} {g n : ℕ} {β α : ℝ}
    (h : Public R g n β α) (draw run fee : ℕ) :
    (install R g n draw run fee).A.units +
      2*(install R g n draw run fee).A.b.count ≤ (size n)^20 := by
  let N := size n
  have hN : 1024 ≤ N := by exact_mod_cast h.window.large
  have hK : mainK n g ≤ 2*N := by exact_mod_cast h.window.ceiling
  have hl : Nat.clog 2 (n+1) ≤ N := (logs h.order).1.trans (logs h.order).2.1
  have hp : N ≤ N^6 := by
    calc
      N = N^1 := by simp
      _ ≤ N^6 := by gcongr; omega
  have hp7 : N^6 ≤ N^7 := by gcongr; omega
  have hs : surveyUnits (mainK n g+1) ≤ 3*N^6 := by
    simp only [surveyUnits]
    omega
  have hf : ((mainK n g+1+1)+(1+1)) ≤ 3*N^6 := by omega
  have hj : jumpUnits (N^6) ≤ 20*N^6 := by
    simp only [jumpUnits]
    omega
  have ht : testUnits (mainK n g+1) (N^6) n ≤ 50*N^7 := by
    simp only [testUnits]
    calc
      _ ≤ 3*N^6 + N*(20*N^6+3*N^6) + 20*N^6 + 3*N^6 := by gcongr
      _ ≤ 50*N^7 := by
        have he : N*N^6 = N^7 := by ring
        nlinarith
  change (kit R g n N draw run).units + 2*(kit R g n N draw run).b.count ≤ N^20
  simp only [Kit.units, kit, lightUnits, examUnits]
  have hb : R.batches * N ≤ N^6 := h.batch_bound
  calc
    _ = 5*(R.batches*N) + 2*(R.batches*N)*N^6*testUnits (mainK n g+1) (N^6) n := by ring
    _ ≤ 5*N^6 + 2*N^6*N^6*testUnits (mainK n g+1) (N^6) n := by gcongr
    _ = 5*N^6 + 2*N^12*testUnits (mainK n g+1) (N^6) n := by ring
    _ ≤ 5*N^6 + 2*N^12*(50*N^7) := by gcongr
    _ ≤ 105*N^19 := by
      have he : N^12*N^7 = N^19 := by ring
      have hp19 : N^6 ≤ N^19 := by gcongr; omega
      nlinarith
    _ ≤ N^20 := by
      have he : N^20 = N^19*N := by ring
      rw [he]
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left (N^19) (show 105 ≤ N by omega)

theorem Public.units_bound {R : Rules} {g n : ℕ} {β α : ℝ}
    (h : Public R g n β α) (draw run fee : ℕ) :
    (install R g n draw run fee).A.units ≤ (size n)^20 :=
  (Nat.le_add_right _ _).trans (h.units_with_calls draw run fee)

end PathPrinting.Electrical.Ten
