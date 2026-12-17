module

public import PathPrinting.MeasuredStep

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Meter

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  (D : Meter Q r L)

abbrev Transition (Q : CutPlan G) (r L : ℕ) := Option (Q.Control r L × ℕ × List V)

def guard (B : ℕ) (write : Bool) (x : Q.Control r L) (n : ℕ) : Paid (Transition Q r L) :=
  let m := n + Calls.charge Q x.visit
  if m ≤ B then
    Paid.send (D.step x) fun z => z.map fun (y, out) => (y,m,if write then out else [])
  else Paid.ret none

theorem guard_cap (B : ℕ) (write : Bool) (x : Q.Control r L) (n : ℕ) :
    Paid.Bound (D.guard B write x n) D.stepCap := by
  simp only [guard]
  split
  · exact (D.step_cap x).send _
  · exact Paid.ret_bound _ _

def debit (B : ℕ) (x : Q.Control r L) (n : ℕ) :=
  if n + Calls.charge Q x.visit ≤ B then D.spec.queryLoad D.σ D.c x else 0

def Matches (B : ℕ) (write : Bool) (x : Q.Control r L) (n : ℕ)
    (z : Transition Q r L) :=
  ∃ R : Answers V r L, R.Correct D.σ D.f D.c D.τ ∧
    (R.calls D.σ D.f).guardStep B write x n = z ∧
    (z = none → D.debit B x n = 0) ∧
    (z ≠ none → (R.calls D.σ D.f).queryLoad D.σ D.c x = D.debit B x n)

variable {D} {x : Q.Control r L} {B n : ℕ} {write : Bool} {out : List V}
  {ts : List (ℕ × V)} {states : List (Q.Control r L)} {z : ℝ}

private theorem Ready.free (h : D.Ready) (x : Q.Control r L)
    (hs : D.step x = Paid.ret (D.spec.step x)) (hz : D.spec.queryLoad D.σ D.c x = 0) :
    Paid.Meets (D.step x) (D.Realizes x) (D.rate * D.spec.queryLoad D.σ D.c x) D.risk := by
  rw [hs,hz,mul_zero]
  exact Paid.ret_meets ⟨_,h.correct,rfl,rfl⟩ le_rfl h.risk_nonneg

theorem Ready.step (h : D.Ready)
    (prev : Adaptive D.σ D.f D.c D.τ B write x n out ts states z) :
    Paid.Meets (D.step x) (D.Realizes x)
      (D.rate * D.spec.queryLoad D.σ D.c x) D.risk := by
  obtain ⟨R,hr,run,_⟩ := prev.fixed h.sound
  obtain ⟨hv,ho,hs,hm,hc,ht⟩ := h.sound
  obtain ⟨ha,hi,_,_,j,_,sp,_⟩ := hr.journal hv ho hs hm hc ht run
  have hx := (hr.next_row hv ho hs hm hc ht run).1
  rcases x with ⟨phase,s,A,x⟩
  change A = Q.stamps D.σ x s.length at ha
  subst A
  change s.length ≤ Q.m at hi
  cases phase with
  | enter =>
    rcases hi.eq_or_lt with he | hl
    · apply h.free
      · simp only [Meter.step,Calls.step,he,↓reduceIte]
      · simp only [Calls.queryLoad,he,↓reduceIte]
    · exact h.descend hx hl (sp.held j hr hv ho hc ht)
  | back =>
    rcases s with _ | ⟨⟨_ | _ | k,tag⟩,s⟩
    · exact h.free _ rfl rfl
    · exact h.free _ rfl rfl
    · exact h.free _ rfl rfl
    · exact h.sibling hx ((Nat.le_succ _).trans hi) (sp.pop.held j hr hv ho hc ht) k tag

/-- Conditional joint answer and price guarantee for the next operation
of any good prefix. The counter test precedes all component calls. -/
theorem Ready.guard (h : D.Ready)
    (prev : Adaptive D.σ D.f D.c D.τ B write x n out ts states z) :
    Paid.Meets (D.guard B write x n) (D.Matches B write x n)
      (D.rate * D.debit B x n) D.risk := by
  simp only [Meter.guard,debit]
  split
  · rename_i hB
    apply (h.step prev).send
    rintro y ⟨R,hr,hs,hm⟩
    have he : (R.calls D.σ D.f).guardStep B write x n =
        y.map (fun (b,o) => (b,n+Calls.charge Q x.visit,if write then o else [])) := by
      simp only [Calls.guardStep,hB,↓reduceIte,hs]
    refine ⟨R,hr,he,?_,fun _ => by simpa only [debit,hB,↓reduceIte] using hm⟩
    intro halt
    rcases prev.completed h.sound hr (he.trans halt) with done | over
    · rw [debit,ite_eq_left hB,done.2.1]
      rfl
    · exact (not_lt_of_ge hB over.2.2.2.1).elim
  · rename_i hB
    rw [mul_zero]
    apply Paid.ret_meets _ le_rfl h.risk_nonneg
    exact ⟨_,h.correct,by simp [Calls.guardStep,hB],by simp [debit,hB],by simp⟩

end PathPrinting.Forest.CutPlan.Meter
