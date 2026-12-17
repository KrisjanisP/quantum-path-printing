module

public import PathPrinting.SharedPrepare
public import PathPrinting.CallWidth

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {u a : ℕ}

/-- Keeping a subset of the cutting positions is affordable. Use the
fixed confidence exponent here: the coarser quadratic window alone
would cost a quadratic number of bits for a subset. -/
theorem listSize_linear (n a : ℕ) (ha : a+20 ≤ Nat.clog 2 n) :
    listSize n (a+3) ≤ (a+20)*Nat.clog 2 n := by
  have hj := (baseLog_spec n (by omega)).1
  have hd : (Nat.clog 2 n + baseLog n - 1) / baseLog n ≤ Nat.clog 2 n := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hj).2
    have h := Nat.mul_le_mul_left (Nat.clog 2 n) hj
    rw [Nat.succ_mul]
    omega
  unfold listSize SeedWalk.count
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left (a+3+7) hd) 10).trans
  nlinarith

namespace CutPlan
variable (Q : CutPlan G)

structure ScanRoom (u a : ℕ) : Prop where
  large : 20 ≤ u
  vertices : Fintype.card V ≤ 2^u
  scale : Q.N ≤ 4*u
  positions : Q.L ≤ u^2
  linear : Q.L ≤ (a+20)*u

variable {Q}

theorem ScanRoom.prep (h : Q.ScanRoom u a) :
    Q.prepPoolSize (2^(400*u)) (2^(1310*u)) ≤ 2^((a+4000)*u) := by
  let z := 2^u
  have hu : 1 ≤ u := by have := h.large; omega
  have huz : u ≤ z := Nat.le_of_lt (Nat.lt_two_pow_self (n := u))
  have hz : 2 ≤ z := by have := h.large; omega
  have one : Room z 1 0 := ⟨hz,by simp⟩
  have vert : Room z (Fintype.card V) 1 := ⟨hz,by simpa [z] using h.vertices⟩
  have hn : Room z Q.N 2 := ⟨hz,by have := h.scale; have := h.large; nlinarith⟩
  have hl : Room z Q.L 2 := ⟨hz,h.positions.trans (Nat.pow_le_pow_left huz _)⟩
  have masks : Room z (2^Q.L) (a+20) :=
    Room.of_bits hu (Nat.pow_le_pow_right (by decide) h.linear)
  have cap := Room.full hu 400
  have edge := Room.full hu 1310
  have step := ((vert.mul edge).mul cap).add one
  have single := one.add (((hn.pow 16).add one).mul step)
  have joint := one.add ((hl.mul (hn.pow 16)).mul step)
  have overload := masks.mul (one.add (hl.mul (single.mul cap)))
  have prep := overload.mul (cap.add joint)
  exact (prep.relax (e := a+4000) (by omega)).bits

namespace Meter
variable {r L : ℕ} {D : Meter Q r L}

theorem LocalCalls.prepare {P : Pricing} (h : D.LocalCalls u P) (hw : Q.ScanRoom u a)
    (s : Stack r L) (A : Q.Stamps) (x y : V) :
    Narrow V (D.prepare s A x y) u (a+4000) P := by
  simp only [Meter.prepare,Narrow]
  apply Shared.mono _ hw.prep
  apply Q.prep_shared
  · intro j a b
    exact (h.edge _ _ _ _ a b (.single A j)).narrow
  · intro S a b
    exact (h.edge _ _ _ _ a b (.combined A S)).narrow

end Meter
end CutPlan

theorem scheme_room (p : G.Walk s t) (T a : ℕ) (hT : T ≤ 8*Fintype.card V)
    (ha : a+20 ≤ Nat.clog 2 (Fintype.card V)) :
    (scheme p T (a+3)).ScanRoom (Nat.clog 2 (Fintype.card V)) a := by
  obtain ⟨hN,hL,_⟩ := scheme_window p T a hT ha
  exact ⟨by omega,Nat.le_pow_clog (by decide) _,hN,hL,listSize_linear _ _ ha⟩

end PathPrinting.Forest
