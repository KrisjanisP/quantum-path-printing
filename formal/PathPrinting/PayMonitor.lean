module

public import PathPrinting.PayTicket
public import PathPrinting.ReadLoop

@[expose] public section
noncomputable section
namespace PathPrinting.Takes

theorem retryJump {S : Type} {Q : Pricing} {b : ℕ}
    {step : S → PMF (Option S)} (hb : ∀ s, Takes Q b (step s))
    (go : S → Bool) (n : ℕ) (s : S) :
    Takes Q (n * b) (Electrical.retryJump go step n s) := by
  induction n generalizing s with
  | zero =>
    simp only [Electrical.retryJump, Nat.zero_mul]
    split <;> exact Takes.pure Q 0 _
  | succ n ih =>
    simp only [Electrical.retryJump, Nat.succ_mul]
    split
    · simpa only [add_comm] using (hb s).bind (fun o => by
        cases o with
        | none => exact Takes.pure Q (n * b) none
        | some t => exact ih t)
    · exact Takes.pure Q (n * b + b) _

theorem monitored {S Z : Type} {Q : Pricing} {r b : ℕ}
    {read : S → PMF Z} {step : S × Z → PMF (Option S)}
    (hr : ∀ s, Takes Q r (read s)) (hb : ∀ z, Takes Q b (step z))
    (go : S × Z → Bool) (n : ℕ) (s : S) :
    Takes Q (r + Nat.clog 2 (n+1) * (b+r))
      (Electrical.monitored read go step n s) := by
  unfold Electrical.monitored
  apply Takes.bind
  · exact (hr s).map _
  · intro a
    apply retryJump
    intro x
    unfold Electrical.rescan
    apply (hb x).bind
    intro o
    cases o with
    | none => exact Takes.pure Q r none
    | some t => exact ((hr t).map _).map _

end PathPrinting.Takes
