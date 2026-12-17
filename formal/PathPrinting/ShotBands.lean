module

public import PathPrinting.ShotBudget
public import PathPrinting.PayBand

@[expose] public section
noncomputable section
namespace PathPrinting
open Confidence Electrical

namespace FixedRead

def firstReturn {P : Inventory} {S X : Type} {w : ℕ}
    {f : S → PMF (S ⊕ X)} (h : ∀ s, FixedRead P w (f s)) (n : ℕ) (s : S) :
    FixedRead P (n*w) (Confidence.firstReturn f n s) := by
  induction n generalizing s with
  | zero =>
    rw [Nat.zero_mul, Confidence.firstReturn]
    exact FixedRead.pure P 0 (none : Option X)
  | succ n ih =>
    rw [Confidence.firstReturn, Nat.succ_mul, Nat.add_comm (n*w) w]
    apply (h s).bind
    intro z
    cases z with
    | inl t => exact ih t
    | inr x => exact FixedRead.pure P (n*w) (some x)

def jump {V S : Type} {G : SimpleGraph V} {P : Inventory} {a b c : ℕ}
    {T : BandTest V S} {μ : PMF (Option G.edgeSet)}
    (hd : FixedRead P a μ) (hc : FixedRead P b (Forest.uniformSymbol Bool))
    (hr : ∀ t v, FixedRead P c (T.read t v))
    (N : Flow.Net V G.edgeSet) (z w : ℝ) (m : ℕ) (s : S) (next : V → S) :
    FixedRead P (2*(m*(a+(b+c)))) (T.jump N μ z w m s next) := by
  let report (t : S) : FixedRead P (a+(b+c)) (T.report N μ t) := by
    unfold BandTest.report
    apply hd.bind
    intro e
    cases e with
    | none => exact FixedRead.pure P (b+c) none
    | some e =>
      exact hc.bind (fun bit => (hr t (Electrical.endpoint N e bit)).map
        (fun x => some (e, bit, x)))
  let select (lo width : ℝ) (t : S) :
      FixedRead P (m*(a+(b+c))) (T.select N μ lo width m t) :=
    FixedRead.firstReturn (fun t => (report t).map (T.decideAt N lo width t)) m t
  let pair : FixedRead P (m*(a+(b+c)) + m*(a+(b+c)))
      (Confidence.pairTry (T.select N μ (z-2*w) w m s)
        (fun u => T.select N μ (z+w) w m (next (BandTest.vertex N u)))) := by
    unfold Confidence.pairTry
    apply (select (z-2*w) w s).bind
    intro u
    cases u with
    | none => exact FixedRead.pure P (m*(a+(b+c))) none
    | some u =>
      exact (select (z+w) w (next (BandTest.vertex N u))).map
        (fun v => v.map (fun v => (u,v)))
  rw [BandTest.jump, two_mul]
  exact pair.map (fun v => v.bind (BandTest.finish N))

end FixedRead
end PathPrinting
