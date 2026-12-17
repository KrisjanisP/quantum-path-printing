module

public import PathPrinting.TestIndex

@[expose] public section
namespace PathPrinting.Hidden
open Physical Forest
variable {K n D : ℕ} {hk : K < n}

/-- Transfer a success predicate on a finite test table back to all
representations, without bounding the ambient answer or output types. -/
theorem PrintsLists.transfer {p q} (h : PrintsLists hk p)
    (ht : ∀ (x : ListTests n) (w : Words n), p (restore x) w.val → q (restore x) w.val) :
    PrintsLists hk q := by
  intro G hG L hL
  obtain ⟨w,hw,ha⟩ := h G hG L hL
  let x : ListTests n := Sum.elim (fun u => .inl ⟨ports G u,Nat.lt_succ_of_le (hG.2.1 u)⟩)
    (fun z => .inr (L.neighbor z.1 z.2))
  have he : restore x = lists L := by funext i; cases i <;> rfl
  refine ⟨w,hw,?_⟩
  rw [← he] at ha ⊢
  exact ht x ⟨w.support,hw.support_nodup⟩ ha

theorem PrintsSlots.transfer {p q} (h : PrintsSlots hk D p)
    (ht : ∀ (x : SlotTests n D) (w : Words n), p (restore x) w.val → q (restore x) w.val) :
    PrintsSlots hk D q := by
  intro G hG P hP
  obtain ⟨w,hw,ha⟩ := h G hG P hP
  let x : SlotTests n D := Sum.elim (fun u => .inl ⟨ports G u,Nat.lt_succ_of_le (hG.2.1 u)⟩)
    (fun z => .inr (P.ask z.1 z.2))
  have he : restore x = slots P := by funext i; cases i <;> rfl
  refine ⟨w,hw,?_⟩
  rw [← he] at ha ⊢
  exact ht x ⟨w.support,hw.support_nodup⟩ ha

theorem PrintsMatrix.transfer {p q} (h : PrintsMatrix hk p)
    (ht : ∀ (x : MatrixTests n) (w : Words n), p x w.val → q x w.val) :
    PrintsMatrix hk q := by
  intro G hG
  obtain ⟨w,hw,ha⟩ := h G hG
  exact ⟨w,hw,ht (matrixRaw G) ⟨w.support,hw.support_nodup⟩ ha⟩

end PathPrinting.Hidden
