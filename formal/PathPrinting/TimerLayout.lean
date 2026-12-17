module

public import PathPrinting.BitPanel
public import PathPrinting.TimerFile

@[expose] public section
namespace PathPrinting.Timer.Chip
open Bits

variable {d w : ℕ}

def ties (d : ℕ) := 5+(d+1)
def temp (d : ℕ) := ties d+(d+1)

theorem header (s : File d w) :
    chunk (pattern s) 0 = s.arg ∧ chunk (pattern s) 1 = oneBit w s.bit ∧
      chunk (pattern s) 2 = s.room ∧ chunk (pattern s) 3 = s.now ∧
      chunk (pattern s) 4 = s.limit := by
  have h : ∀ i, i < 5 → i < slots d := by unfold slots; omega
  unfold pattern
  rw [chunk_encode _ _ (h 0 (by decide)),chunk_encode _ _ (h 1 (by decide)),
    chunk_encode _ _ (h 2 (by decide)),chunk_encode _ _ (h 3 (by decide)),
    chunk_encode _ _ (h 4 (by decide))]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem saved_word (s : File d w) (i : Fin (d+1)) :
    chunk (pattern s) (5+i.val) = (s.saved i).1 := by
  rw [Nat.add_comm 5,pattern,chunk_encode _ _ (show i.val+5 < slots d by unfold slots; omega),
    dite_eq_left (by simp [layout,image,cells_length]; omega)]
  change ((cells id)[i.val]'(by rw [cells_length]; omega)) s = _
  unfold cells
  rw [List.getElem_append_left (by simp),List.getElem_ofFn]
  rfl

theorem saved_tie (s : File d w) (i : Fin (d+1)) :
    chunk (pattern s) (ties d+i.val) = oneBit w (s.saved i).2 := by
  rw [show ties d+i.val = (d+1+i.val)+5 by unfold ties; omega,pattern,
    chunk_encode _ _ (show d+1+i.val+5 < slots d by unfold slots; omega),
    dite_eq_left (by simp [layout,image,cells_length]; omega)]
  change ((cells id)[d+1+i.val]'(by rw [cells_length]; omega)) s = _
  unfold cells
  rw [List.getElem_append_right (by rw [List.length_ofFn]; omega),List.getElem_ofFn]
  simp only [List.length_ofFn,Nat.add_sub_cancel_left]
  rfl

theorem blank (s : File d w) {j : ℕ} (hj : temp d ≤ j) (hl : j < slots d) :
    chunk (pattern s) j = 0 := by
  rw [pattern,chunk_encode _ _ hl,dite_eq_right]
  simp only [layout,image,List.length_cons,cells_length]
  unfold temp ties at hj
  omega

theorem pattern_ext (a : Buffer (slots d) w) (s : File d w)
    (h₀ : chunk a 0 = s.arg) (h₁ : chunk a 1 = oneBit w s.bit)
    (h₂ : chunk a 2 = s.room) (h₃ : chunk a 3 = s.now) (h₄ : chunk a 4 = s.limit)
    (hx : ∀ i : Fin (d+1), chunk a (5+i.val) = (s.saved i).1)
    (hy : ∀ i : Fin (d+1), chunk a (ties d+i.val) = oneBit w (s.saved i).2)
    (hz : ∀ j, temp d ≤ j → j < slots d → chunk a j = 0) :
    a = pattern s := by
  apply chunk_ext
  intro j hj
  obtain ⟨q₀,q₁,q₂,q₃,q₄⟩ := header s
  by_cases h : j < 5
  · rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
      rfl|rfl|rfl|rfl|rfl <;> solve
      | exact h₀.trans q₀.symm
      | exact h₁.trans q₁.symm
      | exact h₂.trans q₂.symm
      | exact h₃.trans q₃.symm
      | exact h₄.trans q₄.symm
  by_cases ht : j < ties d
  · let i : Fin (d+1) := ⟨j-5,by unfold ties at ht; omega⟩
    rw [show j = 5+i.val by dsimp [i]; omega,hx,saved_word]
  by_cases hu : j < temp d
  · let i : Fin (d+1) := ⟨j-ties d,by unfold temp at hu; omega⟩
    rw [show j = ties d+i.val by dsimp [i]; omega,hy,saved_tie]
  exact (hz j (by omega) hj).trans (blank s (by omega) hj).symm

end PathPrinting.Timer.Chip
