module

public import PathPrinting.ClockCalls
public import PathPrinting.NarrowStream

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash SeedWalk CutPlan Terminal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} (p : G.Walk s t)
  (T a : ℕ) (c : V → ℕ) (f : V ↪ Bits (Direction.width (Fintype.card V)))
  (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V))

def savedScale {a : ℕ} : StreamState V a → Option ℕ
  | none => none
  | some ⟨i,_⟩ => some i.val

theorem desk_clocks (hT : T ≤ 8*Fintype.card V) (hn : 2 ≤ Fintype.card V)
    (ha : a+20 ≤ Nat.clog 2 (Fintype.card V)) (hd : ∃ k : ℕ, T = 2^k)
    (hf : f = vertexLabels V) (he : e = (tapeLayouts (Fintype.card V) (by omega)).1)
    (x : Desk V T a) :
    NarrowHead V (CurrentPair (Fintype.card V) a) ((atDesk p T a c f e g).step x)
      (Nat.clog 2 (Fintype.card V)) (a+11000) (officeDraw x) (clockRows p (a+3) c (some T)) := by
  apply NarrowHead.retry
  · intro z
    obtain ⟨_,_,_,_,_,_,hj,_⟩ := scheme_window p T a hT ha
    simp only [atDesk,Meter.writer]
    apply Narrow.send
    exact (clock_root p T (a+3) (fun _ => seeds e z.1) c _ (by omega) hj hd
      (fun _ => ⟨e,z.1,rfl,fun _ => heq_of_eq he⟩)).narrow.mono (by omega)
  · intro z w y
    let D := (controller p T a c f).reload (seeds e z.1) (seeds g z.2)
    have h := D.clock_calls ⟨e,z.1,rfl,fun _ => heq_of_eq he⟩ hf
      (device_window p T a hT hn ha D rfl)
    exact h.tick (scheme_room p T a hT ha) _ _ w y

/-- Case splitting before choosing the pricing keeps the scale tied
to the incoming register, even for an erroneous suspended desk. -/
theorem writer_clocks (hn : 2 ≤ Fintype.card V)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hf : f = vertexLabels V) (he : e = (tapeLayouts (Fintype.card V) (by omega)).1)
    (x : StreamState V a) :
    NarrowHead V (PairSlot V a) (writerStep p a c f e g x)
      (Nat.clog 2 (Fintype.card V)) (a+11002) (streamDraw x)
      (clockRows p (a+5) c (savedScale x)) := by
  rw [show a+11002 = a+2+11000 by omega]
  rcases x with _ | ⟨i,y⟩
  · obtain ⟨_,_,_,_,_,hb,hj,_⟩ := scheme_window p 0 (a+2) (Nat.zero_le _) (by omega)
    simp only [writerStep,Scribe.branch,streamDraw,phaseDraw,savedScale]
    apply NarrowHead.plain
    apply Narrow.send
    apply Narrow.send
    exact (clock_scale p (a+5) c _ (by omega) hb hj).narrow.mono (by omega)
  · simp only [writerStep,Scribe.branch,streamDraw,phaseDraw,savedScale]
    exact (desk_clocks p i.val (a+2) c f e g (Nat.le_of_lt_succ i.isLt) hn (by omega)
      i.dyadic hf he y).send _

theorem stream_clocks (hr : G.Reachable s t) (hn : 2 ≤ Fintype.card V)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) (x : StreamState V a) :
    NarrowHead V (PairSlot V a) (streamStep hr a c x)
      (Nat.clog 2 (Fintype.card V)) (a+11002) (streamDraw x)
      (clockRows (Classical.choice hr) (a+5) c (savedScale x)) := by
  have hu : 0 < Nat.clog 2 (Fintype.card V) := by omega
  simp only [streamStep,dite_eq_left hu]
  exact writer_clocks _ _ _ _ _ _ hn ha rfl rfl _

end PathPrinting.Forest
