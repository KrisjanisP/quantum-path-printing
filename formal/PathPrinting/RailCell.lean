module

public import PathPrinting.RailPoint

@[expose] public section
namespace PathPrinting.Hidden.Rail
open Parity

variable {r q b n : ℕ} {u v : Point r q n} {x : Board r q b}

/-- The direction and position determine the column, in either orientation.
Heap links and the outward directions at the track ends use no cell. -/
def cell : Point r q n → ℕ → Option (Row r × Fin q)
  | .inr (.inl (w,j,_)), 0 =>
    if h : 0 < j.val then some (w,⟨j.val-1,by omega⟩) else none
  | .inr (.inl (w,j,_)), _+1 =>
    if h : j.val < q then some (w,⟨j.val,h⟩) else none
  | _, _ => none

theorem step_cell (w : Row r) (i : Fin q) (a c : ZMod 2) :
    cell (n := n) (rail w i.castSucc a) 1 = some (w,i) ∧
      cell (n := n) (rail w i.succ c) 0 = some (w,i) := by
  simp [rail,cell,i.isLt]

theorem cell_pair (h : Link x u v) : cell u (tag u v) = cell v (tag v u) := by
  cases h with
  | fork => rfl
  | dock s w => cases s <;> simp [cell,tag,hub,rail,endAt]
  | step w i a =>
    have ht := tag_step (n := n) w i a (a+digit x w i)
    have hc := step_cell (n := n) w i a (a+digit x w i)
    rw [ht.1,ht.2,hc.1,hc.2]

theorem cell_symm (h : (graph x).Adj u v) : cell u (tag u v) = cell v (tag v u) := by
  rcases adj.mp h with h | h
  · exact cell_pair h
  · exact (cell_pair h).symm

theorem keep_link {y : Board r q b} (h : Link x u v)
    (he : ∀ w i, cell u (tag u v) = some (w,i) → x w i = y w i) : Link y u v := by
  cases h with
  | fork s a c h₁ h₂ => exact .fork s a c h₁ h₂
  | dock s w => exact .dock s w
  | step w i a =>
    have ht := (tag_step (n := n) w i a (a+digit x w i)).1
    have hc := (step_cell (n := n) w i a (a+digit x w i)).1
    have hxy := he w i (by rw [ht,hc])
    have e : digit x w i = digit y w i := by simp [digit,hxy]
    rw [e]
    exact .step w i a

theorem keep_edge {y : Board r q b} (h : (graph x).Adj u v)
    (he : ∀ w i, cell u (tag u v) = some (w,i) → x w i = y w i) : (graph y).Adj u v := by
  rcases adj.mp h with h|h
  · exact Or.inl (keep_link h he)
  · exact Or.inr (keep_link h (by rw [← cell_pair h] at he; exact he))

/-- Every incident direction remains occupied, even when the vertex
at the other end changes. -/
theorem transfer (y : Board r q b) (h : (graph x).Adj u v) :
    ∃ z, (graph y).Adj u z ∧ tag u z = tag u v := by
  rcases adj.mp h with h|h
  · cases h with
    | fork s a c h₁ h₂ => exact ⟨_,Or.inl (.fork s a c h₁ h₂),rfl⟩
    | dock s w => exact ⟨_,Or.inl (.dock s w),rfl⟩
    | step w i a =>
      refine ⟨_,Or.inl (.step w i a),?_⟩
      rw [(tag_step _ _ _ _).1,(tag_step _ _ _ _).1]
  · cases h with
    | fork s a c h₁ h₂ => exact ⟨_,Or.inr (.fork s a c h₁ h₂),rfl⟩
    | dock s w => exact ⟨_,Or.inr (.dock s w),rfl⟩
    | step w i a =>
      let c := a+digit x w i
      refine ⟨rail w i.castSucc (c-digit y w i),Or.inr ?_,?_⟩
      · simpa only [sub_add_cancel] using
          Link.step (n := n) (x := y) w i (c-digit y w i)
      · rw [(tag_step _ _ _ _).2,(tag_step _ _ _ _).2]

end PathPrinting.Hidden.Rail
