module

public import PathPrinting.RailPoint

@[expose] public section
namespace PathPrinting.Hidden.Braid
open Parity Rail

variable {r q n : ℕ}

abbrev Track (r q : ℕ) := Bool × Row r × Fin (q+1)
abbrev TrackPoint (r q : ℕ) := Row r × Fin (q+1) × ZMod 2

private def trackColor (s : Bool) : ZMod 2 := if s then 1 else 0

private def trackBit (a : ZMod 2) : Bool := decide (a = 1)

private theorem trackBit_color (s : Bool) : trackBit (trackColor s) = s := by
  cases s <;> rfl

private theorem trackColor_bit (a : ZMod 2) : trackColor (trackBit a) = a := by
  fin_cases a <;> rfl

private def trackColumn (w : Row r) (s : Bool) (i : Row r) (j : Fin (q+1)) :
    Fin (q+1) :=
  if s = true ∧ i ≠ w then j.rev else j

private theorem trackColumn_involutive (w : Row r) (s : Bool) (i : Row r)
    (j : Fin (q+1)) : trackColumn w s i (trackColumn w s i j) = j := by
  by_cases h : s = true ∧ i ≠ w <;> simp [trackColumn, h]

/-- Orient each arm away from its heap. The connector and the free
track of the winning row both run in increasing column order. -/
def tracks (x : Board r q 1) (w : Row r) : Track r q ≃ TrackPoint r q where
  toFun := fun (s,i,j) =>
    let k := if s = true ∧ i ≠ w then j.rev else j
    (i,k,(if s then 1 else 0) + twist x i k)
  invFun := fun (i,k,a) =>
    let s := decide (a - twist x i k = 1)
    (s,i,if s = true ∧ i ≠ w then k.rev else k)
  left_inv := by
    rintro ⟨s,i,j⟩
    let k := trackColumn w s i j
    let t := trackBit (trackColor s + twist x i k - twist x i k)
    change (t,i,trackColumn w t i k) = (s,i,j)
    rw [show t = s by simp only [t, add_sub_cancel_right, trackBit_color]]
    exact congrArg (fun l => (s,i,l)) (trackColumn_involutive w s i j)
  right_inv := by
    rintro ⟨i,k,a⟩
    let t := trackBit (a - twist x i k)
    let l := trackColumn w t i (trackColumn w t i k)
    change (i,l,trackColor t + twist x i l) = (i,k,a)
    rw [show l = k from trackColumn_involutive w t i k]
    simp only [t, trackColor_bit, sub_add_cancel]

def spot (x : Board r q 1) (w : Row r) (s : Bool) (i : Row r) (j : Fin (q+1)) :
    Point r q n :=
  .inr (.inl (tracks x w (s,i,j)))

private theorem spot_eq_rail (x : Board r q 1) (w : Row r) (s : Bool)
    (i : Row r) (j : Fin (q+1)) :
    spot (n := n) x w s i j =
      rail i (trackColumn w s i j) (trackColor s + twist x i (trackColumn w s i j)) :=
  rfl

theorem spot_left (x : Board r q 1) (w i : Row r) :
    spot (n := n) x w false i 0 = rail i 0 0 := by
  simp [spot_eq_rail, trackColumn, trackColor, twist_left]

theorem spot_right {x : Board r q 1} {w : Row r} (hx : Full x w) (i : Row r) :
    rail (n := n) i (Fin.last q) 0 =
      if i = w then spot x w false w (Fin.last q) else spot x w true i 0 := by
  by_cases h : i = w
  · subst i
    have ht : twist x w (Fin.last q) = 0 := by
      simpa [twist_right] using hx w
    simp [spot_eq_rail, trackColumn, trackColor, ht]
  · have ht : twist x i (Fin.last q) = 1 := by
      simpa [twist_right, h] using hx i
    have hsum : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h, spot_eq_rail, trackColumn, trackColor, Fin.rev_zero, ht, hsum]

theorem spot_adj (x : Board r q 1) (w : Row r) (s : Bool) (i : Row r) (j : Fin q) :
    (Rail.graph (n := n) x).Adj (spot x w s i j.castSucc) (spot x w s i j.succ) := by
  have edge (l : Fin q) : (Rail.graph (n := n) x).Adj
      (rail i l.castSucc (trackColor s + twist x i l.castSucc))
      (rail i l.succ (trackColor s + twist x i l.succ)) := by
    rw [twist_step, ← add_assoc]
    exact adj.mpr (Or.inl (Link.step i l _))
  by_cases h : s = true ∧ i ≠ w
  · simpa only [spot_eq_rail, trackColumn, ite_eq_left h, Fin.rev_castSucc, Fin.rev_succ]
      using (edge j.rev).symm
  · simpa only [spot_eq_rail, trackColumn, ite_eq_right h] using edge j

theorem step_spots (x : Board r q 1) (w i : Row r) (j : Fin q) (a : ZMod 2) :
    let u := rail (n := n) i j.castSucc a
    let v := rail (n := n) i j.succ (a + digit x i j)
    ∃ (s : Bool) (l : Fin q),
      (u = spot x w s i l.castSucc ∧ v = spot x w s i l.succ) ∨
      (v = spot x w s i l.castSucc ∧ u = spot x w s i l.succ) := by
  let s := trackBit (a - twist x i j.castSucc)
  have hc : trackColor s + twist x i j.castSucc = a := by
    dsimp only [s]
    rw [trackColor_bit, sub_add_cancel]
  have hs : trackColor s + twist x i j.succ = a + digit x i j := by
    rw [twist_step, ← add_assoc, hc]
  by_cases h : s = true ∧ i ≠ w
  · refine ⟨s, j.rev, Or.inr ⟨?_, ?_⟩⟩
    · simp only [spot_eq_rail, trackColumn, ite_eq_left h, Fin.rev_castSucc, Fin.rev_rev, hs]
    · simp only [spot_eq_rail, trackColumn, ite_eq_left h, Fin.rev_succ, Fin.rev_rev, hc]
  · refine ⟨s, j, Or.inl ⟨?_, ?_⟩⟩
    · simp only [spot_eq_rail, trackColumn, ite_eq_right h, hc]
    · simp only [spot_eq_rail, trackColumn, ite_eq_right h, hs]

end PathPrinting.Hidden.Braid
