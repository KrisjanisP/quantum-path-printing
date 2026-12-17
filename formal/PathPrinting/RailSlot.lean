module

public import PathPrinting.RailRank

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden.Rail
open Parity

variable {r q b n : ℕ} {u v : Point r q n} {x : Board r q b}

/-- Heap vertices use singleton banks. Each of the (at most two)
directions at a track vertex is given b consecutive slot numbers. -/
def bank (b : ℕ) (u : Point r q n) := if widthAt u = 2 then b else 1

def offset (x : Board r q b) (u v : Point r q n) :=
  match cell u (tag u v) with
  | none => 0
  | some (w,i) => (x w i).2.val

def number (x : Board r q b) (u v : Point r q n) : ℕ :=
  bank b u * rank b u v + offset x u v

theorem bank_pos (hb : 0 < b) (u : Point r q n) : 0 < bank b u := by
  unfold bank
  split <;> omega

theorem bank_cell {w : Row r} {i : Fin q} {t : ℕ} (hc : cell u t = some (w,i)) :
    bank b u = b := by
  cases u with
  | inl a => cases a; simp [cell] at hc
  | inr => rfl

theorem offset_lt (hb : 0 < b) (x : Board r q b) (u v : Point r q n) :
    offset x u v < bank b u := by
  unfold offset
  cases he : cell u (tag u v) with
  | none => exact bank_pos hb u
  | some a =>
    rcases a with ⟨w,i⟩
    rw [bank_cell he]
    exact Fin.isLt _

theorem number_div (hb : 0 < b) (x : Board r q b) (u v : Point r q n) :
    number x u v / bank b u = rank b u v := by
  rw [number,Nat.mul_add_div (bank_pos hb u),Nat.div_eq_of_lt (offset_lt hb x u v),Nat.add_zero]

theorem number_lt {D : ℕ} (hb : 0 < b) (hd : 3 ≤ D) (hw : 2*b ≤ D) (h : (graph x).Adj u v) :
    number x u v < D := by
  have hr := (rank_lt h).trans_le (count_le b u)
  have he : bank b u * widthAt u ≤ D := by
    unfold bank
    split
    next hh => rw [hh,Nat.mul_comm]; exact hw
    · have h₃ : widthAt u ≤ 3 := by cases u <;> simp [widthAt]
      simpa using h₃.trans hd
  calc
    _ < bank b u * (rank b u v + 1) := by
      rw [number,Nat.mul_succ]
      exact Nat.add_lt_add_left (offset_lt hb x u v) _
    _ ≤ _ := (Nat.mul_le_mul_left _ hr).trans he

theorem single_bank (x : Board r q 1) (u v : Point r q n) : number x u v = rank 1 u v := by
  have ho := offset_lt (by decide : 0 < 1) x u v
  have h : bank 1 u = 1 := by simp [bank]
  rw [h] at ho
  rw [number,h,one_mul,show offset x u v = 0 by omega,Nat.add_zero]

end PathPrinting.Hidden.Rail
