module

public import PathPrinting.ShotPanel
public import PathPrinting.ShotStripe
public import PathPrinting.SortPick
public import PathPrinting.TableDecodeList

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Board
open Balls.Table Spool
open scoped GraphFlow

variable {V I E : Type} {n K m N : ℕ}

def decodeBook (t : OrderBook n) := (readList Fin.val t.1,t.2.val)

theorem decode_order (ω : ℕ → Option E) (n : ℕ) (cmp : ℕ → ℕ → Bool) :
    decodeBook (orderBook ω n cmp) = sort cmp (indices ω n) := by
  have hl := indices_bound ω n
  have hp := sort_perm cmp (indices ω n)
  apply Prod.ext
  · rw [orderBook_eq]
    apply readList_pack (hp.length_eq.le.trans hl)
    intro x hx
    have h := List.mem_range.mp (List.mem_filter.mp (hp.mem_iff.mp hx)).1
    exact Nat.min_eq_left h.le
  · exact orderBook_count ω n cmp

def selectBook (k : ℕ) (t : OrderBook n) : Option (List ℕ × ℕ) × ℕ :=
  let r := decodeBook t
  let ans := match k with
    | 0 => none
    | j+1 => r.1[j]?.map fun a => (r.1.take (j+1),a)
  (ans,r.2)

theorem select_order (ω : ℕ → Option E) (n k : ℕ) (cmp : ℕ → ℕ → Bool) :
    selectBook k (orderBook ω n cmp) = pick ω n k cmp := by
  rw [selectBook.eq_def,decode_order]
  cases k <;> rfl

variable (v : Fin n → Option E) (k : ℕ)

def keepBook (z : Fin n → Fin (K+1)) :=
  let key := fun i => if h : i < n then (z ⟨i,h⟩).val else K
  let r := selectBook k (orderBook (batchStream v) n fun i j => decide (key j ≤ key i))
  let ans := match r.1 with
    | none => ([],0)
    | some (t,j) => (t,key j + 2)
  (ans,r.2)

theorem keepBook_eq (z : Fin n → Fin (K+1)) : keepBook v k z = keepKeys v k z := by
  simp only [keepBook,select_order,keepKeys,keep]
  rfl

def rankBook (z : Fin n → Fin (m+1)) :=
  let t := orderBook (batchStream v) n fun i j => decide (entry z i ≤ entry z j)
  ((pickSlot k t).map (entry z),t.2.val)

theorem rankBook_eq (z : Fin n → Fin (m+1)) : rankBook v k z = rankCounts v k z := by
  simp only [rankBook,pickSlot_order,orderBook_count,rankCounts,cut,Option.map_map]
  rfl

/-- At the ranking boundary keep one key per draw, or one score per draw
in the later admission batch. This does not count the sorting workspace. -/
abbrev Ranking (D : SimpleGraph V) (I : Type) (n m : ℕ) :=
  (Fin n → Option (Stamped D I)) × (Fin n → Fin (m+1)) × OrderBook n

variable [Fintype V] [Fintype I] (D : SimpleGraph V)

theorem ranking_card (hv : Fintype.card V ≤ 2^N) (hi : Fintype.card I ≤ 2^N)
    {a b : ℕ} (hn : n+1 ≤ 2^a) (hm : m+1 ≤ 2^b) :
    Fintype.card (Ranking D I n m) ≤ 2^(n*(4*N+1+b+(a+1))+2*a) := by
  have vec {X : Type} [Fintype X] {u : ℕ} (h : Fintype.card X ≤ 2^u) :
      Fintype.card (Fin n → X) ≤ 2^(n*u) := by
    rw [Fintype.card_fun,Fintype.card_fin,Nat.mul_comm n,pow_mul]
    exact Nat.pow_le_pow_left h n
  have hc : Fintype.card (Fin (n*n+1)) ≤ 2^(2*a) := by
    rw [Fintype.card_fin,two_mul,pow_add]
    exact (show n*n+1 ≤ (n+1)*(n+1) by nlinarith).trans (Nat.mul_le_mul hn hn)
  have hf : Fintype.card (Fin (n+1)) ≤ 2^a := by rwa [Fintype.card_fin]
  have hg : Fintype.card (Fin (m+1)) ≤ 2^b := by rwa [Fintype.card_fin]
  apply (card_prod (vec (draw_card D hv hi))
    (card_prod (vec hg) (card_prod (vec (card_option hf)) hc))).trans
  exact le_of_eq (by congr 1; ring)

theorem ranking_bits (hv : Fintype.card V ≤ 2^N) (hi : Fintype.card I ≤ 2^N)
    (hn : n ≤ N^6) (hm : m ≤ 5*N ∨ m ≤ N^200) :
    Fintype.card (Ranking D I n m) ≤ 2^(n*(210*N+2)+12*N) := by
  have hit (j : ℕ) (hj : j ≠ 0) : N^j+1 ≤ 2^(j*N) := by
    rw [Nat.mul_comm j N,pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self hj
  have hs : m+1 ≤ 2^(200*N) := by
    rcases hm with h|h
    · exact (Nat.succ_le_succ (show m ≤ 200*N by omega)).trans Nat.lt_two_pow_self
    · exact (Nat.succ_le_succ h).trans (hit _ (by decide))
  apply (ranking_card D hv hi ((Nat.succ_le_succ hn).trans (hit _ (by decide))) hs).trans
  exact le_of_eq (by congr 1; ring)

end PathPrinting.Electrical.Board
