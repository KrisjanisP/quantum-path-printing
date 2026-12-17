module

public import PathPrinting.PrepareWidth
public import PathPrinting.GuardRecipe

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Meter.LocalCalls

open Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G} {r L u a : ℕ}
  {D : Meter Q r L} {P : Pricing} (h : D.LocalCalls u P)

include h

theorem replay (hu : 1 ≤ u) (s : Stack r L) (A : Q.Stamps) (x : V) :
    Narrow V (D.boundary s A x) u 2621 P := by
  unfold boundary
  split
  · exact Narrow.ret (P := P) _
  · split
    · exact (h.edge _ _ _ _ _ _ (.boundary A s.length)).narrow.mono (by decide)
    · apply Narrow.seq (e := 1310) (h.read _ _ _ _ (.plain A)).narrow hu
      intro reply
      split
      · exact Narrow.ret (P := P) _
      · exact (h.edge _ _ _ _ _ _ (.boundary A s.length)).narrow

theorem encode (hu : 1 ≤ u) (s : Stack r L) (A : Q.Stamps) (x : V)
    (out : Option (V × V)) : Narrow V (D.chooseCode s A x out) u 3932 P := by
  rcases out with _|⟨v,z⟩
  · exact Narrow.ret (P := P) _
  · simp only [chooseCode]
    split
    · apply Narrow.seq (e := 2621) (h.estimate _ _ _ (.plain A)).narrow hu
      intro U
      apply Narrow.seq (e := 1310) (h.estimate _ _ _ (.plain A)).narrow hu
      intro B
      exact (h.tag _ _ _ _ _ U B (.plain A)).narrow
    · exact Narrow.ret (P := P) _

variable (hw : Q.ScanRoom u a)
include hw

/-- Includes arbitrary malformed control data. Only the supported
residuals for this particular input control are counted. -/
theorem step (b : Q.Control r L) : Narrow V (D.step b) u (a+11000) P := by
  have hu : 1 ≤ u := by have := hw.large; omega
  rcases b with ⟨phase,s,A,x⟩
  cases phase with
  | enter =>
    rw [Meter.step]
    split
    · exact Narrow.ret (P := P) _
    split
    · unfold descend
      refine Narrow.mono (Narrow.seq (e := a+7933) (h.replay hu _ _ _) hu ?_) (by omega)
      intro e
      refine Narrow.mono (Narrow.seq (e := 3932) (h.prepare hw _ _ _ _) hu ?_) (by omega)
      intro b
      exact (h.encode hu _ _ _ _).send _
    · exact Narrow.ret (P := P) _
  | back =>
    rcases s with _ | ⟨⟨_ | _ | n,tag⟩,s⟩
    · exact Narrow.ret (P := P) _
    · exact Narrow.ret (P := P) _
    · exact Narrow.ret (P := P) _
    · rw [Meter.step,sibling]
      refine Narrow.mono (Narrow.seq (e := 1310) (h.replay hu _ _ _) hu ?_) (by omega)
      intro e
      unfold cross
      exact (h.edge _ _ _ _ _ _ (.combined A _)).narrow.send _

theorem guard (B : ℕ) (w : Bool) (x : Q.Control r L) (n : ℕ) :
    Narrow V (D.guard B w x n) u (a+11000) P := by
  simp only [Meter.guard]
  split
  · exact (h.step hw x).send _
  · exact Narrow.ret (P := P) _

theorem tick (lim : Limits) (B : ℕ) (w : Bool) (z : Option (Cell V lim B)) :
    Narrow V (D.tick lim B w z) u (a+11000) P := by
  rw [Meter.tick]
  split
  · exact Narrow.ret (P := P) _
  · exact (h.guard hw _ _ _ _).send _

end PathPrinting.Forest.CutPlan.Meter.LocalCalls
