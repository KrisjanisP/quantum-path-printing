module

public import PathPrinting.TimerArithmetic
public import PathPrinting.TimerFile

@[expose] public section
namespace PathPrinting.Timer.Chip
open Bits

private theorem cell_word {d w : ℕ} (i : Fin (d+1)) :
    (fun s : File d w => (s.saved i).1) ∈ cells id := by
  exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

private theorem cell_flag {d w : ℕ} (i : Fin (d+1)) :
    flag w (fun s : File d w => (s.saved i).2) ∈ cells id := by
  exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

private def extra (d w : ℕ) : Bank (File d w) w :=
  File.arg :: cells id

private def middle (d w : ℕ) : Bank (File d w) w :=
  [File.now, File.limit, fun s => s.limit - s.now,
   flag w (fun s => (s.now + s.arg).ule s.limit),
   fun s => if (s.now + s.arg).ule s.limit then s.now + s.arg else s.limit] ++
   extra d w

private theorem stop_mem {d w : ℕ} : (fun s => s.stop) ∈ middle d w := by
  apply List.mem_append_left
  simp only [List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

private theorem initial {d w : ℕ} :
    Net (slots d) 1 (layout d w) ([File.now, File.limit, File.arg] ++ extra d w) := by
  apply Net.layer (image_length id) (by simp [extra, cells_length, slots]; omega)
  apply Layer.copy
  intro x hx
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with (rfl | rfl | rfl) | hx
  all_goals simp_all [image, extra]
  aesop

private theorem arithmetic {d w : ℕ} (hw : 0 < w) :
    Net (slots d) (3*w+16) ([File.now, File.limit, File.arg] ++ extra d w)
      (middle d w) := by
  apply Net.widen ((Net.saturate hw File.now File.limit File.arg).frame (extra d w))
  simp [extra, cells_length, slots]
  omega

private theorem finish_spend {d w : ℕ} :
    Net (slots d) 1 (middle d w) (image (step Op.spend : File d w → File d w)) := by
  apply Net.layer (by simp [middle, extra, cells_length, slots]; omega) (image_length _)
  apply Layer.copy
  intro x hx
  simp only [image, step, List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | hx
  · simp [middle, extra]
  · simp [middle, extra, File.fits, File.reach]
  · simp [middle, extra]
  · exact stop_mem
  · simp [middle, extra]
  · have hc : cells (step Op.spend : File d w → File d w) = cells id := by rfl
    rw [hc] at hx
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)

private theorem finish_push {d w : ℕ} :
    Net (slots d) 1 (middle d w) (image (step Op.push : File d w → File d w)) := by
  apply Net.layer (by simp [middle, extra, cells_length, slots]; omega) (image_length _)
  intro x hx
  simp only [image, step, List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | hx
  · apply Emit.copy; simp [middle, extra]
  · apply Emit.copy; simp [middle, extra, File.fits, File.reach]
  · apply Emit.copy; simp [middle, extra]
  · apply Emit.copy; simp [middle, extra]
  · apply Emit.copy
    exact stop_mem
  · simp only [cells, List.mem_append, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · by_cases hi : i.val = 0
      · apply Emit.copy; simp [middle, extra, step, File.down, hi]
      · apply Emit.copy
        simp only [step, File.down, hi, ite_false]
        simp [middle, extra, cell_word]
    · by_cases hi : i.val = 0
      · apply Emit.copy; simp [middle, extra, step, File.down, hi, File.fits, File.reach]
      · apply Emit.copy
        simp only [step, File.down, hi, ite_false]
        simp [middle, extra, cell_flag]

private theorem finish_pop {d w : ℕ} :
    Net (slots d) 1 (layout d w) (image (step Op.pop : File d w → File d w)) := by
  apply Net.layer (image_length _) (image_length _)
  intro x hx
  simp only [image, step, List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | hx
  · apply Emit.copy; simp [image]
  · apply Emit.copy; simp [image, cell_flag]
  · apply Emit.copy; simp [image]
  · apply Emit.copy; simp [image]
  · apply Emit.copy; simp [image, cell_word]
  · simp only [cells, List.mem_append, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · by_cases hi : i.val+1 < d+1
      · apply Emit.copy
        simp only [step, File.up, hi, dite_true]
        simp [image, cell_word]
      · simpa [step, File.up, hi] using (Emit.const (A := layout d w) (0 : BitVec w))
    · by_cases hi : i.val+1 < d+1
      · apply Emit.copy
        simp only [step, File.up, hi, dite_true]
        simp [image, cell_flag]
      · simpa only [step, File.up, hi, dite_false] using
          (Emit.flag (A := layout d w) (w := w) (Wire.const false).gate)

theorem network {d w : ℕ} (hw : 0 < w) (op : Op) :
    Net (slots d) (layers w) (layout d w)
      (image (step op : File d w → File d w)) := by
  cases op with
  | spend => exact Net.more (Net.seq (Net.seq initial (arithmetic hw)) finish_spend) (by simp [layers]; omega)
  | push => exact Net.more (Net.seq (Net.seq initial (arithmetic hw)) finish_push) (by simp [layers]; omega)
  | pop => exact Net.more finish_pop (by simp [layers])

end PathPrinting.Timer.Chip
