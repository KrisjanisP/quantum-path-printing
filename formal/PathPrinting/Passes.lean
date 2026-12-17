module

public import PathPrinting.Ordered
public import PathPrinting.Guarded
public import PathPrinting.WalkTrace

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.CutPlan.Calls

open SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {σ : Q.Seeds} {r L : ℕ} {C : Q.Calls r L} {ok : V → Stack r L → Prop}

theorem Exact.pass (h : C.Exact σ ok) (hQ : Q.Valid) (hr : Q.rootOK σ)
    (hs : Q.Safe σ) (hm : Q.h Q.m = 1) (write : Bool) (B : ℕ)
    (hb : Q.fullCounter σ ≤ B) :
    ∃ out ts, C.Guarded B write (Q.start r L) 0 (Q.stop r L) (Q.fullCounter σ) out ts ∧
      (if write then Q.source::out else out) = (if write then Q.route.support else []) ∧
      Q.Visits σ 0 Q.route ts ∧ ts.length ≤ (Q.m+1)*Fintype.card V := by
  obtain ⟨out, ts, hrun, hout, _, hv, hc⟩ := h.ordered hQ hr hs hm
  have hc' : charge Q ts = Q.fullCounter σ := hc
  have hg := hrun.within write (n := 0) (B := B) (by simpa [hc'] using hb)
  refine ⟨if write then out else [], ts, ?_, ?_, hv, hv.length_le⟩
  · simpa [hc'] using hg
  · cases write <;> simp [hout]

theorem Exact.reject (h : C.Exact σ ok) (hQ : Q.Valid) (hr : Q.rootOK σ)
    (hs : Q.Safe σ) (hm : Q.h Q.m = 1) (B : ℕ) (hb : B < Q.fullCounter σ) :
    ∃ b us vs rest, Q.Visits σ 0 Q.route (us ++ b.visit ++ rest) ∧
      C.Run (Q.start r L) b vs us ∧
      C.Guarded B false (Q.start r L) 0 b (charge Q us) [] us ∧
      charge Q us ≤ B ∧ B < charge Q us + charge Q b.visit ∧
      C.guardStep B false b (charge Q us) = none ∧ b.phase = .enter := by
  obtain ⟨out, ts, hrun, _, _, hv, hc⟩ := h.ordered hQ hr hs hm
  have hc' : charge Q ts = Q.fullCounter σ := hc
  obtain ⟨b, us, vs, rest, he, hprefix, hg, hle, hgt, hstop, hphase⟩ :=
    hrun.over false (n := 0) (B := B) (by omega) (by simpa [hc'] using hb)
  refine ⟨b, us, vs, rest, ?_, hprefix, ?_, ?_, ?_, ?_, hphase⟩
  · simpa [← he] using hv
  · simpa using hg
  · simpa using hle
  · simpa using hgt
  · simpa using hstop

theorem Exact.pair {D : Q.Calls r L} {ok' : V → Stack r L → Prop}
    (h : C.Exact σ ok) (h' : D.Exact σ ok') (hQ : Q.Valid) (hr : Q.rootOK σ)
    (hs : Q.Safe σ) (hm : Q.h Q.m = 1) (B : ℕ) (hb : Q.fullCounter σ ≤ B) :
    ∃ out ts₁ ts₂,
      C.Guarded B false (Q.start r L) 0 (Q.stop r L) (Q.fullCounter σ) [] ts₁ ∧
      D.Guarded B true (Q.start r L) 0 (Q.stop r L) (Q.fullCounter σ) out ts₂ ∧
      Q.source :: out = Q.route.support ∧
      Q.Visits σ 0 Q.route ts₁ ∧ Q.Visits σ 0 Q.route ts₂ := by
  obtain ⟨out₁, ts₁, hg₁, ho₁, hv₁, _⟩ := h.pass hQ hr hs hm false B hb
  obtain ⟨out₂, ts₂, hg₂, ho₂, hv₂, _⟩ := h'.pass hQ hr hs hm true B hb
  simp only [Bool.false_eq_true, ↓reduceIte] at ho₁
  subst out₁
  exact ⟨out₂, ts₁, ts₂, hg₁, hg₂, by simpa using ho₂, hv₁, hv₂⟩

end PathPrinting.Forest.CutPlan.Calls
