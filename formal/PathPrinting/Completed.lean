module

public import PathPrinting.Passes
public import PathPrinting.GuardTrace

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.CutPlan.Calls

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}

theorem Guarded.unique_stop {x y z : Q.Control r L} {n m k B : ℕ}
    {write : Bool} {out out' : List V} {ts ts' : List (ℕ × V)}
    {C : Q.Calls r L}
    (h : C.Guarded B write x n y m out ts)
    (h' : C.Guarded B write x n z k out' ts')
    (hy : C.guardStep B write y m = none)
    (hz : C.guardStep B write z k = none) :
    y = z ∧ m = k ∧ out = out' ∧ ts = ts' := by
  induction h generalizing z k out' ts' with
  | done a n =>
    cases h' with
    | done => exact ⟨rfl, rfl, rfl, rfl⟩
    | more step rest => rw [hy] at step; contradiction
  | @more a b d n m k out head ts step rest ih =>
    cases h' with
    | done => rw [hz] at step; contradiction
    | @more _ b' z _ m' k' out' head' ts' step' rest' =>
      rw [step] at step'
      cases step'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih rest' hy hz
      exact ⟨rfl, rfl, rfl, rfl⟩

variable [Fintype V] {σ : Q.Seeds} {C : Q.Calls r L}
  {ok : V → Stack r L → Prop}

theorem Exact.completed (h : C.Exact σ ok) (hQ : Q.Valid) (hr : Q.rootOK σ)
    (hs : Q.Safe σ) (hm : Q.h Q.m = 1) {B : ℕ} {write : Bool}
    {b : Q.Control r L} {m : ℕ} {out : List V} {ts : List (ℕ × V)}
    (hguard : C.Guarded B write (Q.start r L) 0 b m out ts)
    (halt : C.guardStep B write b m = none) :
    (Q.fullCounter σ ≤ B ∧ b = Q.stop r L ∧ m = Q.fullCounter σ ∧
      (if write then Q.source::out else out) = (if write then Q.route.support else [])) ∨
    (B < Q.fullCounter σ ∧ b.phase = .enter ∧ m ≤ B ∧
      B < m + charge Q b.visit ∧ (write = false → out = [])) := by
  by_cases hb : Q.fullCounter σ ≤ B
  · obtain ⟨out', ts', hg, ho, _, _⟩ := h.pass hQ hr hs hm write B hb
    have hstop : C.guardStep B write (Q.stop r L) (Q.fullCounter σ) = none := by
      simp [guardStep, CutPlan.stop, Calls.step, Control.visit, charge]
    obtain ⟨rfl, rfl, rfl, _⟩ := hguard.unique_stop hg halt hstop
    exact Or.inl ⟨hb, rfl, rfl, ho⟩
  · have hb' : B < Q.fullCounter σ := Nat.lt_of_not_ge hb
    obtain ⟨stream, trace, hrun, _, _, _, hc⟩ := h.ordered hQ hr hs hm
    have hc' : charge Q trace = Q.fullCounter σ := hc
    obtain ⟨b', us, vs, rest, _, _, hg, hle, hgt, hstop, hphase⟩ :=
      hrun.over write (n := 0) (B := B) (by omega) (by simpa [hc'] using hb')
    obtain ⟨rfl, rfl, rfl, _⟩ := hguard.unique_stop hg halt hstop
    right
    refine ⟨hb', hphase, by simpa using hle, by simpa using hgt, ?_⟩
    intro hw
    simp [hw]

end PathPrinting.Forest.CutPlan.Calls
