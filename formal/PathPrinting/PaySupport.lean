module

public import PathPrinting.PayMonitor
public import PathPrinting.PayAllow

@[expose] public section
noncomputable section
namespace PathPrinting.Takes

/-- Extend the supported continuations to a total recipe by reusing one
supported continuation on impossible replies. This is a law comparison. -/
theorem bind_on {Q : Pricing} {A B : Type} {p : PMF A} {w s : ℕ}
    {f : A → PMF B} (h : Takes Q w p)
    (hf : ∀ a ∈ p.support, Takes Q s (f a)) : Takes Q (w+s) (p.bind f) := by
  classical
  obtain ⟨a₀, ha₀⟩ := p.support_nonempty
  let g : A → PMF B := fun a => if a ∈ p.support then f a else f a₀
  have hg : ∀ a, Takes Q s (g a) := by
    intro a
    by_cases ha : a ∈ p.support
    · simpa only [g, ite_eq_left ha] using hf a ha
    · simpa only [g, ite_eq_right ha] using hf a₀ ha₀
  have he : p.bind f = p.bind g := Paid.bind_support p (by
    intro a ha
    simp only [g, ite_eq_left ha])
  rw [he]
  exact h.bind hg

theorem retryJump_on {S : Type} {Q : Pricing} {b : ℕ}
    {step : S → PMF (Option S)} {P : S → Prop}
    (hb : ∀ s, P s → Takes Q b (step s))
    (hc : ∀ s, P s → ∀ t, some t ∈ (step s).support → P t)
    (go : S → Bool) (n : ℕ) (s : S) (hs : P s) :
    Takes Q (n*b) (Electrical.retryJump go step n s) ∧
      ∀ t, some t ∈ (Electrical.retryJump go step n s).support → P t := by
  induction n generalizing s with
  | zero =>
    simp only [Electrical.retryJump, Nat.zero_mul]
    split
    · exact ⟨Takes.pure Q 0 _, by simp⟩
    · exact ⟨Takes.pure Q 0 _, by simpa using hs⟩
  | succ n ih =>
    simp only [Electrical.retryJump, Nat.succ_mul]
    split
    · constructor
      · simpa only [add_comm] using (hb s hs).bind_on (fun o ho => by
          cases o with
          | none => exact Takes.pure Q (n*b) none
          | some t => exact (ih t (hc s hs t ho)).1)
      · intro t ht
        obtain ⟨o, ho, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
        cases o with
        | none => simp at ht
        | some u => exact (ih u (hc s hs u ho)).2 t ht
    · exact ⟨Takes.pure Q (n*b+b) _, by simpa using hs⟩

theorem monitored_on {S Z : Type} {Q : Pricing} {r b : ℕ}
    {read : S → PMF Z} {step : S × Z → PMF (Option S)}
    (hr : ∀ s, Takes Q r (read s))
    (hb : ∀ a : S × Z, a.2 ∈ (read a.1).support → Takes Q b (step a))
    (go : S × Z → Bool) (n : ℕ) (s : S) :
    Takes Q (r+Nat.clog 2 (n+1)*(b+r)) (Electrical.monitored read go step n s) ∧
    ∀ a : S × Z, some a ∈ (Electrical.monitored read go step n s).support →
      a.2 ∈ (read a.1).support := by
  let P : S × Z → Prop := fun a => a.2 ∈ (read a.1).support
  have hi (t : S) : ∀ a, a ∈ (Electrical.inspect read t).support → P a := by
    intro a ha
    obtain ⟨z, hz, he⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
    subst a
    exact hz
  have hp (a : S × Z) (ha : P a) : Takes Q (b+r) (Electrical.rescan read step a) := by
    unfold Electrical.rescan
    apply (hb a ha).bind
    intro o
    cases o with
    | none => exact Takes.pure Q r none
    | some t => exact ((hr t).map _).map _
  have hc (a : S × Z) (_ha : P a) (t : S × Z)
      (ht : some t ∈ (Electrical.rescan read step a).support) : P t := by
    unfold Electrical.rescan at ht
    obtain ⟨o, _, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    cases o with
    | none => simp at ht
    | some u =>
      obtain ⟨v, hv, he⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
      have : v = t := Option.some.inj he
      subst v
      exact hi u t hv
  constructor
  · unfold Electrical.monitored
    apply ((hr s).map _).bind_on
    intro a ha
    exact (retryJump_on hp hc go _ a (hi s a ha)).1
  · intro a ha
    unfold Electrical.monitored at ha
    obtain ⟨v, hv, ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp ha
    exact (retryJump_on hp hc go _ v (hi s v hv)).2 a ha

end PathPrinting.Takes
