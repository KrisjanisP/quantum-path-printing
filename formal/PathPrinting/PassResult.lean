module

public import PathPrinting.StepLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Meter

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  (D : Meter Q r L)

abbrev Report (V : Type) := Bool × List V

/-- In the specification, `out` is the prefix already written. -/
def Result (B : ℕ) (write : Bool) (out : List V) (w : Report V) :=
  (w.1 = true ↔ Q.fullCounter D.σ ≤ B) ∧
  (write = false → out ++ w.2 = []) ∧
  (write = true → w.1 = true → Q.source :: (out ++ w.2) = Q.route.support)

def stopped (B : ℕ) (x : Q.Control r L) (n : ℕ) : Report V :=
  (decide (n + Calls.charge Q x.visit ≤ B),[])

def attach (head : List V) (w : Report V) : Report V := (w.1,head ++ w.2)

def allowance := D.rate * (passRate (Fintype.card V) *
  Real.sqrt ((Q.route.length:ℝ)*Terminal.volume G Q.source D.c))

variable {D} {x y : Q.Control r L} {B n m a T : ℕ} {write : Bool} {out head : List V}
  {ts : List (ℕ × V)} {states : List (Q.Control r L)} {z : ℝ}

theorem Result.attach {w : Report V} (h : D.Result B write (out ++ head) w) :
    D.Result B write out (Meter.attach head w) := by
  simpa only [Result,Meter.attach,List.append_assoc] using h

theorem Matches.halt (h : D.Matches B write x n none) (ok : D.Ready)
    (prev : Adaptive D.σ D.f D.c D.τ B write x n out ts states z) :
    D.debit B x n = 0 ∧ D.Result B write out (stopped B x n) := by
  obtain ⟨R,hr,he,hz,_⟩ := h
  refine ⟨hz rfl,?_⟩
  rcases prev.completed ok.sound hr he with done | over
  · obtain ⟨hb,rfl,rfl,ho⟩ := done
    cases write <;> simp [Result,stopped,stop,Control.visit,Calls.charge,hb] <;> exact ho
  · obtain ⟨hb,_,_,hm,ho⟩ := over
    simpa [Result,stopped,not_le.mpr hm,not_le.mpr hb] using ho

theorem Matches.advance (h : D.Matches B write x n (some (y,m,head)))
    (prev : Adaptive D.σ D.f D.c D.τ B write x n out ts states z) :
    Adaptive D.σ D.f D.c D.τ B write y m (out ++ head) (ts ++ x.visit)
      (states ++ [x]) (z + D.debit B x n) := by
  obtain ⟨R,hr,he,_,hc⟩ := h
  rw [← hc (by simp)]
  exact .snoc prev hr he

theorem Ready.remaining (h : D.Ready) (pr : Protected D.f D.c T a D.σ D.τ)
    (prev : Adaptive D.σ D.f D.c D.τ (Q.N^12*T) write x n out ts states z) :
    x.Fits (memory (Fintype.card V) a) ∧ 0 ≤ D.allowance - D.rate*z ∧
      states.length ≤ 2*(Q.N^12*T) := by
  obtain ⟨hf,hz⟩ := prev.allowance h.sound pr
  obtain ⟨hlen,_,ht,hn,_⟩ := prev.resources h.sound
  exact ⟨hf,sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hz) D.rate_nonneg),by omega⟩

end PathPrinting.Forest.CutPlan.Meter
