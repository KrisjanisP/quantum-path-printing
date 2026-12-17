module

public import PathPrinting.ReplySwitch
public import PathPrinting.StepTrace
public import PathPrinting.Completed
public import PathPrinting.RootStage

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {r L : ℕ} (σ : Q.Seeds) (f : V ↪ Bits r) (c : V → ℕ) (τ : Fin L → Seed r)
  (B : ℕ) (write : Bool)

/-- Every transition can have a different witness to its local answer
and charge. Witnesses, visits, control traces and accumulated load are
proof observations. The step takes only the control and counter. -/
inductive Adaptive : Q.Control r L → ℕ → List V → List (ℕ × V) →
    List (Q.Control r L) → ℝ → Prop
  | start : Adaptive (Q.start r L) 0 [] [] [] 0
  | snoc {b d m k out head ts states z} {D : Answers V r L}
      (prev : Adaptive b m out ts states z)
      (local_ok : D.Correct σ f c τ)
      (step : (D.calls σ f).guardStep B write b m = some (d,k,head)) :
      Adaptive d k (out ++ head) (ts ++ b.visit) (states ++ [b])
        (z + (D.calls σ f).queryLoad σ c b)

variable {σ f c τ B write} {b : Q.Control r L} {m : ℕ} {out : List V}
  {ts : List (ℕ × V)} {states : List (Q.Control r L)} {z : ℝ}

namespace Adaptive

/-- The order of quantifiers matters: choose a common table *after*
observing the prefix. There is no simultaneous correct-table event. -/
theorem fixed (h : Adaptive σ f c τ B write b m out ts states z) (ok : Sound σ f c τ) :
    ∃ R : Answers V r L, R.Correct σ f c τ ∧
      let a := Q.start r L
      let C := R.calls σ f
      C.Guarded B write a 0 b m out ts ∧
        C.trace (Calls.duration a b ts) a = states ∧ C.totalLoad σ c a b ts = z := by
  induction h with
  | start =>
    exact ⟨_,Answers.ideal_correct ok.valid σ f c τ,.done _ _,
      by simp [Calls.duration,Calls.trace],by simp [Calls.totalLoad,Calls.duration,Calls.trace]⟩
  | @snoc b d m k out head ts states z D prev hd step ih =>
    obtain ⟨R,hR,run,trace,load⟩ := ih
    obtain ⟨P,hP,hg,he,hl,hs,hq⟩ := hR.switch ok hd run
    obtain ⟨hg',he'⟩ := hg.snoc (Nat.zero_le _) (hs.trans step)
    refine ⟨P,hP,hg',by rw [he',he,trace],?_⟩
    unfold Calls.totalLoad
    rw [he',List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,hq]
    exact congrArg (· + _) (hl.trans load)

theorem resources (h : Adaptive σ f c τ B write b m out ts states z) (ok : Sound σ f c τ) :
    states.length + Calls.potential b = 2*ts.length ∧
      ts.length ≤ (Q.m+1)*Fintype.card V ∧ ts.length ≤ m ∧ m ≤ B ∧
      ∀ a ∈ b.frames, 0 < a.remaining := by
  obtain ⟨_,hr,run,rfl,_⟩ := h.fixed ok
  exact hr.steps ok.valid ok.root ok.safe ok.last ok.positive ok.tagged run

theorem allowance {T a : ℕ}
    (h : Adaptive σ f c τ (Q.N^12*T) write b m out ts states z) (ok : Sound σ f c τ)
    (pr : Protected f c T a σ τ) :
    b.Fits (memory (Fintype.card V) a) ∧
    ((states.length+1:ℕ):ℝ) + z ≤ passRate (Fintype.card V) *
      Real.sqrt ((Q.route.length:ℝ)*Terminal.volume G Q.source c) := by
  obtain ⟨R,hR,run,rfl,rfl⟩ := h.fixed ok
  obtain ⟨bounded,hb⟩ := pr R hR run
  exact ⟨bounded.fits,hb⟩

/-- The terminal check may itself use a new correct witness. Stopping
is either a complete pass or precisely the first over-budget entry. -/
theorem completed (h : Adaptive σ f c τ B write b m out ts states z) (ok : Sound σ f c τ)
    {D : Answers V r L} (hd : D.Correct σ f c τ)
    (halt : (D.calls σ f).guardStep B write b m = none) :
    (Q.fullCounter σ ≤ B ∧ b = Q.stop r L ∧ m = Q.fullCounter σ ∧
      (if write then Q.source::out else out) = (if write then Q.route.support else [])) ∨
    (B < Q.fullCounter σ ∧ b.phase = .enter ∧ m ≤ B ∧
      B < m + Calls.charge Q b.visit ∧ (write = false → out = [])) := by
  obtain ⟨_,hr,run,_⟩ := h.fixed ok
  obtain ⟨_,hp,hg,_,_,hs,_⟩ := hr.switch ok hd run
  exact (hp.exact ok.valid ok.root ok.positive ok.tagged).completed
    ok.valid ok.root ok.safe ok.last hg (hs.trans halt)

end Adaptive
end PathPrinting.Forest.CutPlan
