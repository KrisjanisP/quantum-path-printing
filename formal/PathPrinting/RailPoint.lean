module

public import PathPrinting.RailGraph

@[expose] public section
namespace PathPrinting.Hidden.Rail
open Parity

variable {r q b n : ℕ}

/-- Heap: parent, even child, odd child. A leaf uses 1 for its attachment.
Rail: left and right, including any attachment at the boundary. -/
def tag : Point r q n → Point r q n → ℕ
  | .inl (_,u), .inl (_,v) => if v.val < u.val then 0 else 1 + v.val % 2
  | .inl _, _ => 1
  | .inr (.inl _), .inl (s,_) => if s then 1 else 0
  | .inr (.inl (_,j,_)), .inr (.inl (_,k,_)) => if k.val < j.val then 0 else 1
  | _, _ => 0

def widthAt : Point r q n → ℕ
  | .inl _ => 3
  | _ => 2

theorem tag_lt (u v : Point r q n) : tag u v < widthAt u := by
  rcases u with ⟨s,u⟩|⟨w,j,a⟩|u <;> rcases v with ⟨t,v⟩|⟨z,k,c⟩|v <;>
    simp only [tag,widthAt] <;> (try split) <;> omega

theorem tag_step (w : Row r) (i : Fin q) (a c : ZMod 2) :
    tag (n := n) (rail w i.castSucc a) (rail w i.succ c) = 1 ∧
    tag (n := n) (rail w i.succ c) (rail w i.castSucc a) = 0 := by
  simp [tag,rail]

def twist (x : Board r q b) (w : Row r) (j : Fin (q+1)) : ZMod 2 :=
  ∑ i ∈ Finset.range j.val, if h : i < q then digit x w ⟨i,h⟩ else 0

theorem twist_left (x : Board r q b) (w : Row r) : twist x w 0 = 0 := by simp [twist]

theorem twist_right (x : Board r q b) (w : Row r) : twist x w (Fin.last q) = parity (x w) := by
  simp only [twist,Fin.val_last,parity,Finset.sum_fin_eq_sum_range,digit]

theorem twist_step (x : Board r q b) (w : Row r) (i : Fin q) :
    twist x w i.succ = twist x w i.castSucc + digit x w i := by
  simp [twist,Finset.sum_range_succ,i.isLt]

end PathPrinting.Hidden.Rail
