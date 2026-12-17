module

public import PathPrinting.ProbeWidth
public import PathPrinting.GuardMachines
public import PathPrinting.NarrowHead
public import PathPrinting.TimedStream

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash SeedWalk CutPlan Terminal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} (p : G.Walk s t)
  (T a : ℕ) (c : V → ℕ) (f : V ↪ Bits (Direction.width (Fintype.card V)))
  (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V))

def streamDraw {a : ℕ} (x : StreamState V a) : Bool :=
  phaseDraw (S := fun i : ScaleSlot (Fintype.card V) => Desk V i.val (a+2))
    (fun _ => officeDraw) x

theorem desk_narrow (hT : T ≤ 8*Fintype.card V) (hn : 2 ≤ Fintype.card V)
    (ha : a+20 ≤ Nat.clog 2 (Fintype.card V)) (x : Desk V T a) :
    NarrowHead V (CurrentPair (Fintype.card V) a) ((atDesk p T a c f e g).step x)
      (Nat.clog 2 (Fintype.card V)) (a+11000) (officeDraw x) := by
  apply NarrowHead.retry
  · intro z
    obtain ⟨_,_,_,_,_,_,hj,_⟩ := scheme_window p T a hT ha
    simp only [atDesk,Meter.writer]
    apply Narrow.send
    exact (root_fixed _ _ _ _ _ (by omega) hj).narrow.mono (by omega)
  · intro z w y
    let D := (controller p T a c f).reload (seeds e z.1) (seeds g z.2)
    exact (device_plans p T a hT hn ha D rfl).restrict.tick (scheme_room p T a hT ha)
      _ _ w y

theorem writer_narrow (hn : 2 ≤ Fintype.card V)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) (x : StreamState V a) :
    NarrowHead V (PairSlot V a) (writerStep p a c f e g x)
      (Nat.clog 2 (Fintype.card V)) (a+11002) (streamDraw x) := by
  rw [show a+11002 = a+2+11000 by omega]
  simp only [writerStep,streamDraw]
  apply NarrowHead.branch
  · obtain ⟨_,_,_,_,_,hb,hj,_⟩ := scheme_window p 0 (a+2) (Nat.zero_le _) (by omega)
    apply Narrow.send
    exact (scale_fixed _ _ _ _ _ (by omega) hb hj).narrow.mono (by omega)
  · intro i y
    exact desk_narrow p i.val (a+2) c f e g (Nat.le_of_lt_succ i.isLt) hn (by omega) y

/-- Covers the whole stream state space, including the initial scale
probe and a pending retry. The draw flag is read from the stored state. -/
theorem stream_narrow (hr : G.Reachable s t) (hn : 2 ≤ Fintype.card V)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) (x : StreamState V a) :
    NarrowHead V (PairSlot V a) (streamStep hr a c x)
      (Nat.clog 2 (Fintype.card V)) (a+11002) (streamDraw x) := by
  have hu : 0 < Nat.clog 2 (Fintype.card V) := by omega
  simp only [streamStep,dite_eq_left hu]
  exact writer_narrow _ _ _ _ _ _ hn ha _

end PathPrinting.Forest
