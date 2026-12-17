module

public import PathPrinting.GramLimit
public import PathPrinting.TestTables

@[expose] public section
namespace PathPrinting.Deferred
open Physical Hidden
variable {K n T D : ℕ} (hn : 2 ≤ n) (hl : 16*Real.logb 2 n ≤ K) {hk : K < n}

include hn hl

set_option synthInstance.maxSize 256

theorem limit_list {p : ℕ → (Request n 2 → Neighbor n) → PMF (List (Fin n))}
    (hp : ∀ j, Measured T (p j)) (h : PrintsLists hk (Approaches p)) :
    Real.sqrt ((n:ℝ)*K) ≤ 4608*T := by
  obtain ⟨c,hc⟩ := Panel.limit (fun x : ListTests n => restore x)
    (fun w : Words n => w.val) sanitize sanitize_eq hp
  obtain ⟨hK,hlog⟩ := length_range hn hl
  exact list_quantum hK hlog c (h.transfer hc)

theorem limit_slots (hd : 3 ≤ D)
    {p : ℕ → (Request n (width D) → Reply n (width D)) → PMF (List (Fin n))}
    (hp : ∀ j, Measured T (p j)) (h : PrintsSlots hk D (Approaches p)) :
    Real.sqrt ((n:ℝ)*D*K) ≤ 9216*T := by
  obtain ⟨c,hc⟩ := Panel.limit (fun x : SlotTests n D => restore x)
    (fun w : Words n => w.val) sanitize sanitize_eq hp
  obtain ⟨hK,hlog⟩ := length_range hn hl
  exact slots_quantum hK hlog hd c (h.transfer hc)

theorem limit_matrix {p : ℕ → (Fin n × Fin n → Word 1) → PMF (List (Fin n))}
    (hp : ∀ j, Measured T (p j)) (h : PrintsMatrix hk (Approaches p)) :
    (n:ℝ)*Real.sqrt K ≤ 6967296*T := by
  obtain ⟨c,hc⟩ := Panel.limit (fun x : MatrixTests n => x)
    (fun w : Words n => w.val) sanitize sanitize_eq hp
  obtain ⟨hK,hlog⟩ := length_range hn hl
  exact matrix_quantum hK hlog c (h.transfer hc)

end PathPrinting.Deferred
