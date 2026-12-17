module

public import PathPrinting.PayTicket
public import PathPrinting.BandJump

@[expose] public section
noncomputable section
namespace PathPrinting
open Confidence Electrical

namespace Takes

theorem firstReturn {Q : Pricing} {S X : Type} {w : ℕ}
    {f : S → PMF (S ⊕ X)} (h : ∀ s, Takes Q w (f s)) (n : ℕ) (s : S) :
    Takes Q (n*w) (Confidence.firstReturn f n s) := by
  induction n generalizing s with
  | zero => simpa [Confidence.firstReturn] using Takes.pure Q 0 (none : Option X)
  | succ n ih =>
    simpa [Confidence.firstReturn, Nat.succ_mul, Nat.add_comm] using
      (h s).bind (fun z => match z with
        | .inl t => ih t
        | .inr x => Takes.pure Q (n*w) (some x))

theorem jump {V S : Type} {G : SimpleGraph V} {Q : Pricing} {a b c : ℕ}
    {T : BandTest V S} {μ : PMF (Option G.edgeSet)}
    (hd : Takes Q a μ) (hc : Takes Q b (Forest.uniformSymbol Bool))
    (hr : ∀ t v, Takes Q c (T.read t v))
    (N : Flow.Net V G.edgeSet) (z w : ℝ) (m : ℕ) (s : S) (next : V → S) :
    Takes Q (2*(m*(a+(b+c)))) (T.jump N μ z w m s next) := by
  have report (t : S) : Takes Q (a+(b+c)) (T.report N μ t) := by
    unfold BandTest.report
    apply hd.bind
    intro e
    cases e with
    | none => exact Takes.pure Q (b+c) none
    | some e =>
      exact hc.bind (fun bit => (hr t (Electrical.endpoint N e bit)).map
        (fun x => some (e, bit, x)))
  have select (lo width : ℝ) (t : S) :
      Takes Q (m*(a+(b+c))) (T.select N μ lo width m t) := by
    apply Takes.firstReturn
    intro t
    exact (report t).map (T.decideAt N lo width t)
  unfold BandTest.jump Confidence.pairTry
  have h : Takes Q (m*(a+(b+c)) + m*(a+(b+c)))
      ((T.select N μ (z-2*w) w m s).bind fun
        | none => PMF.pure none
        | some u => (T.select N μ (z+w) w m (next (BandTest.vertex N u))).map
            (fun v => v.map (fun v => (u,v)))) := by
    apply (select (z-2*w) w s).bind
    intro u
    cases u with
    | none => exact Takes.pure Q (m*(a+(b+c))) none
    | some u =>
      exact (select (z+w) w (next (BandTest.vertex N u))).map
        (fun v => v.map (fun v => (u,v)))
  rw [two_mul]
  convert h.map (fun v => v.bind (BandTest.finish N)) using 1
  congr 2
  funext u
  cases u <;> rfl

end Takes
end PathPrinting
