module

public import PathPrinting.PassEngine

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Meter

open SimpleGraph
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  {D : Meter Q r L} {T a : ℕ}

/-- First-error induction. The remaining work is the original allowance
minus the sum of *reference* debits already covered. The realized bills
need not be equal to these debits or to each other on different runs. -/
theorem Ready.play (h : D.Ready) (pr : Protected D.f D.c T a D.σ D.τ)
    {write : Bool} (fuel : ℕ) {x : Q.Control r L} {n : ℕ} {out : List V}
    {ts : List (ℕ × V)} {states : List (Q.Control r L)} {z : ℝ}
    (prev : Adaptive D.σ D.f D.c D.τ (Q.N^12*T) write x n out ts states z)
    (more : 2*(Q.N^12*T) < states.length + fuel) :
    Paid.Meets (D.play (memory (Fintype.card V) a) (Q.N^12*T) write fuel x n)
      (D.Result (Q.N^12*T) write out) (D.allowance - D.rate*z) (fuel*D.risk) := by
  classical
  induction fuel generalizing x n out ts states z with
  | zero =>
    have := (h.remaining pr prev).2.2
    omega
  | succ fuel ih =>
    obtain ⟨fits,hleft,_⟩ := h.remaining pr prev
    rw [Meter.play,ite_eq_left fits]
    let b := D.debit (Q.N^12*T) x n
    rw [show D.allowance - D.rate*z =
      D.rate*b + (D.allowance - D.rate*(z+b)) by ring,
      show ((fuel+1:ℕ):ℝ)*D.risk = D.risk + fuel*D.risk by push_cast; ring]
    have hε := mul_nonneg (Nat.cast_nonneg (α := ℝ) fuel) h.risk_nonneg
    apply (h.guard prev).seq hε
    rintro (_|⟨y,m,head⟩) hm
    · obtain ⟨h0,halt⟩ := hm.halt h prev
      apply Paid.ret_meets halt _ hε
      simpa only [b,h0,add_zero] using hleft
    · have hp := hm.advance prev
      have hmore : 2*(Q.N^12*T) < (states ++ [x]).length + fuel := by
        rw [List.length_append,List.length_singleton]
        omega
      exact (ih hp hmore).send (fun _ hw => hw.attach)

def passRisk (D : Meter Q r L) (T : ℕ) := ((2*(Q.N^12*T)+1:ℕ):ℝ)*D.risk

/-- A single actual measured pass. Under the structural tape conditions
the only randomness here is the sequence of fresh component calls. -/
theorem Ready.run (h : D.Ready) (pr : Protected D.f D.c T a D.σ D.τ) (write : Bool) :
    Paid.Meets (D.run T a write) (D.Result (Q.N^12*T) write [])
      D.allowance (D.passRisk T) := by
  have hg := h.play pr (write := write) (2*(Q.N^12*T)+1) .start
    (by simp only [List.length_nil,zero_add]; omega)
  simpa only [Meter.run,passRisk,mul_zero,sub_zero] using hg

end PathPrinting.Forest.CutPlan.Meter
