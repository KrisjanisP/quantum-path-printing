module

public import PathPrinting.HitImage
public import PathPrinting.TestTables

@[expose] public section
namespace PathPrinting.Hidden.Toss
open Physical
variable {K n T D : ℕ} (hn : 2 ≤ n) (hl : 16*Real.logb 2 n ≤ K) {hk : K < n}

include hn hl

theorem limit_list (s : ℕ → Toss (Request n 2) (Neighbor n) (Fin n) T)
    (h : PrintsLists hk (Approves s)) : n ≤ 3072*T := by
  obtain ⟨q,hq⟩ := limit (fun x : ListTests n => restore x) (fun w : Words n => w.val) s
  obtain ⟨hK,hlog⟩ := length_range hn hl
  exact list_classical hK hlog q (h.transfer hq)

theorem limit_slots (hd : 3 ≤ D)
    (s : ℕ → Toss (Request n (width D)) (Reply n (width D)) (Fin n) T)
    (h : PrintsSlots hk D (Approves s)) : n*D ≤ 6144*T := by
  obtain ⟨q,hq⟩ := limit (fun x : SlotTests n D => restore x) (fun w : Words n => w.val) s
  obtain ⟨hK,hlog⟩ := length_range hn hl
  exact slots_classical hK hlog hd q (h.transfer hq)

theorem limit_matrix (s : ℕ → Toss (Fin n × Fin n) (Word 1) (Fin n) T)
    (h : PrintsMatrix hk (Approves s)) : n^2 ≤ 3145728*T := by
  obtain ⟨q,hq⟩ := limit (fun x : MatrixTests n => x) (fun w : Words n => w.val) s
  obtain ⟨hK,hlog⟩ := length_range hn hl
  exact matrix_classical hK hlog q (h.transfer hq)

end PathPrinting.Hidden.Toss
