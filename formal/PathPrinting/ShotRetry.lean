module

public import PathPrinting.ShotBudget
public import PathPrinting.PaySupport

@[expose] public section
noncomputable section
namespace PathPrinting.FixedRead

theorem inspect_good {S Z : Type} {read : S → PMF Z}
    (good : S × Z → Prop) (hg : ∀ a : S × Z, a.2 ∈ (read a.1).support → good a)
    (s : S) (a : S × Z) (ha : a ∈ (Electrical.inspect read s).support) : good a := by
  obtain ⟨z, hz, he⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
  subst a
  exact hg (s,z) hz

theorem rescan_good {S Z : Type} {read : S → PMF Z} {step : S × Z → PMF (Option S)}
    (good : S × Z → Prop) (hg : ∀ a : S × Z, a.2 ∈ (read a.1).support → good a)
    (a t : S × Z) (ht : some t ∈ (Electrical.rescan read step a).support) : good t := by
  unfold Electrical.rescan at ht
  obtain ⟨o, _, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
  cases o with
  | none => simp at ht
  | some u =>
    obtain ⟨v, hv, he⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    have : v = t := Option.some.inj he
    subst v
    exact inspect_good good hg u t hv

private theorem retryJump_good {S : Type} {step : S → PMF (Option S)}
    (good : S → Prop) (hc : ∀ s, good s → ∀ t, some t ∈ (step s).support → good t)
    (go : S → Bool) (n : ℕ) (s : S) (hs : good s) :
    ∀ t, some t ∈ (Electrical.retryJump go step n s).support → good t := by
  induction n generalizing s with
  | zero =>
    simp only [Electrical.retryJump]
    split
    · simp
    · simpa using hs
  | succ n ih =>
    simp only [Electrical.retryJump]
    split
    · intro t ht
      obtain ⟨o, ho, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
      cases o with
      | none => simp at ht
      | some u => exact ih u (hc s hs u ho) t ht
    · simpa using hs

def retryJumpIf {S : Type} {P : Inventory} {b : ℕ} {step : S → PMF (Option S)}
    (good : S → Prop) [DecidablePred good]
    (hb : ∀ s, good s → FixedRead P b (step s))
    (hc : ∀ s, good s → ∀ t, some t ∈ (step s).support → good t)
    (go : S → Bool) (n : ℕ) (s : S) (hs : good s) :
    FixedRead P (n*b) (Electrical.retryJump go step n s) := by
  letI : DecidablePred (fun o : Option S => Option.elim o True good) :=
    fun
    | none => isTrue True.intro
    | some t => inferInstanceAs (Decidable (good t))
  induction n generalizing s with
  | zero =>
    simp only [Electrical.retryJump, Nat.zero_mul]
    split <;> exact pure P 0 _
  | succ n ih =>
    simp only [Electrical.retryJump, Nat.succ_mul]
    split
    · rw [Nat.add_comm (n*b) b]
      refine (hb s hs).bindIf (fun o => Option.elim o True good) ?_ none ?_
      · rintro (_ | t) ht
        · exact True.intro
        · exact hc s hs t ht
      · rintro (_ | t) ht
        · exact pure P (n*b) none
        · exact ih t ht
    · exact pure P (n*b+b) _

/-- Build a fixed-price monitored reading with the supplied public guard.
The plan rejects on the fallback branch without testing PMF support. -/
def monitoredIf {S Z : Type} {P : Inventory} {r b : ℕ}
    {read : S → PMF Z} {step : S × Z → PMF (Option S)}
    (good : S × Z → Prop) [DecidablePred good]
    (hr : ∀ s, FixedRead P r (read s))
    (hg : ∀ a : S × Z, a.2 ∈ (read a.1).support → good a)
    (hb : ∀ a, good a → FixedRead P b (step a))
    (go : S × Z → Bool) (n : ℕ) (s : S) :
    FixedRead P (r+Nat.clog 2 (n+1)*(b+r)) (Electrical.monitored read go step n s) := by
  have hr' (a : S × Z) (ha : good a) : FixedRead P (b+r) (Electrical.rescan read step a) := by
    unfold Electrical.rescan
    apply (hb a ha).bind
    intro o
    cases o with
    | none => exact pure P r none
    | some t => exact ((hr t).map _).map _
  unfold Electrical.monitored
  refine ((hr s).map _).bindIf good (inspect_good good hg s) none ?_
  exact retryJumpIf good hr' (fun a _ => rescan_good good hg a) go _

/-- Every non-rejecting monitored output satisfies the guard. -/
theorem monitored_good {S Z : Type} {read : S → PMF Z} {step : S × Z → PMF (Option S)}
    (good : S × Z → Prop) (hg : ∀ a : S × Z, a.2 ∈ (read a.1).support → good a)
    (go : S × Z → Bool) (n : ℕ) (s : S) :
    ∀ a, some a ∈ (Electrical.monitored read go step n s).support → good a := by
  intro a ha
  unfold Electrical.monitored at ha
  obtain ⟨v, hv, ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp ha
  exact retryJump_good good (fun u _ => rescan_good good hg u) go _
    v (inspect_good good hg s v hv) a ha

end PathPrinting.FixedRead
