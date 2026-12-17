module

public import PathPrinting.FlatControl
public import PathPrinting.StopScale

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Dispatch

open Flat
variable {V : Type} [Fintype V] {a F B : ℕ}
  {G : SimpleGraph V} {s t : V} {hr : G.Reachable s t} {c : V → ℕ}
  {r : Dispatch V a} {φ : StreamState V a → ℕ}

/-- A guard at a tick boundary is fused with the start instruction.
A rejected tick issues no request and performs no write. -/
def stopAt (r : Dispatch V a) (bad : StreamState V a → Bool) (F B : ℕ) :
    Flat (Instruction V (PairSlot V a)) V (Frame V a F B)
  | ⟨x,k,b,none⟩ =>
    if bad x then .halt (some false) 0 else r.code F B ⟨x,k,b,none⟩
  | ⟨x,k,b,some i⟩ => r.code F B ⟨x,k,b,some i⟩

theorem stopAt_large (r : Dispatch V a) (K : ℕ) (i : ScaleSlot (Fintype.card V))
    (d : Desk V i.val (a+2)) (k : Fin (F+1)) (b : Fin (B+1)) (hi : 8*K < i.val) :
    r.stopAt (overScale K) F B ⟨some ⟨i,d⟩,k,b,none⟩ = .halt (some false) 0 := by
  rw [stopAt,ite_eq_left ((overScale_iff K i d).mpr hi)]

theorem stopAt_small (r : Dispatch V a) (K : ℕ) (i : ScaleSlot (Fintype.card V))
    (d : Desk V i.val (a+2)) (k : Fin (F+1)) (b : Fin (B+1)) (hi : i.val ≤ 8*K) :
    r.stopAt (overScale K) F B ⟨some ⟨i,d⟩,k,b,none⟩ =
      r.code F B ⟨some ⟨i,d⟩,k,b,none⟩ := by
  rw [stopAt,ite_eq_right (mt (overScale_iff K i d).mp hi.not_gt)]

theorem Realizes.stop_checked (h : r.Realizes hr c)
    (hc : Scribe.Amortized (streamStep hr a c) φ)
    (bad : StreamState V a → Bool) (F B : ℕ) :
    Checked (r.stopAt bad F B) r.invariant bank (credit φ) := by
  rintro ⟨x,k,b,_ | i⟩ hi
  · rw [stopAt]
    split
    · simp [Sound,bank,credit]
    · exact h.checked hc F B _ hi
  · exact h.checked hc F B _ hi

end PathPrinting.Forest.Dispatch
