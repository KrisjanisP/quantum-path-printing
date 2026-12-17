module

public import PathPrinting.BallRun
public import PathPrinting.StreamPower
public import PathPrinting.WritePrefix

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph Slots Paid

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {s t : V}
  {p : G.Walk s t} {b A K : ℕ} {α M : ℝ} {c : V → ℕ} {P : Settings}

def Settings.program (P : Settings) (G : SimpleGraph V) (c : V → ℕ) (b A : ℕ)
    (α : ℝ) (s t : V) (K : ℕ) (M : ℝ) :=
  let N := Fintype.card V
  (P.writer G c b A α).limited (P.fuel b α N) (P.start s t) ⌈P.price b α N K M⌉₊

/-- This ledger caps the sum of walk powers. A timeout preserves earlier
writes. The implementation of the steps inside a table call is separate. -/
theorem Settings.bound (P : Settings) (G : SimpleGraph V) (c : V → ℕ) (b A : ℕ)
    (α : ℝ) (s t : V) (K : ℕ) (M : ℝ) :
    Bound (P.program G c b A α s t K M) ⌈P.price b α (Fintype.card V) K M⌉₊ :=
  Scribe.limited_bound _ _ _ _

omit [Fintype V] [LinearOrder V] in
theorem limit_print {X : Type} {step : Scribe V X} {u : X} {k m : ℕ} {T δ : ℝ}
    (h : Meets (step.run k u) (fun z => z.1 = true ∧ Shortest G s t z.2) T δ)
    (ht : T ≤ m) :
    Meets (step.limited k u m) (Forest.Printed G s t) T δ := by
  have hs := h.timeout ht
  rw [← Scribe.limited_eq,meets_send_iff] at hs
  refine hs.weaken ?_ le_rfl le_rfl
  rintro ⟨o,w⟩ ⟨⟨q,l⟩,he,hq,v,hv,hl,_⟩
  cases o with
  | none => simp [Scribe.observe] at he
  | some a =>
    obtain ⟨rfl,rfl⟩ := (show a = q ∧ w = l by simpa [Scribe.observe] using he)
    exact ⟨congrArg some hq,v,v.isPath_of_length_eq_dist hv,hv,hl⟩

theorem Promise.deadline (hw : Promise p b A α) (h : P.Ready b A α) (hc : Capacity G c)
    (hm : OnePin.mass (cut G s (weight c)) ≤ M)
    (hcap : P.cap b α G s c p.length) (hL : 4*(p.length:ℝ) ≤ (2:ℝ)^P.levels)
    (hk : G.dist s t ≤ K) :
    let N := Fintype.card V
    Meets (P.program G c b A α s t K M) (Forest.Printed G s t)
      (P.price b α N p.length M) ((P.heightCap N:ℝ)*(2*p.length*P.risk)) := by
  intro N
  have hl := (P.price_mono b α N (hw.shortest.trans_le hk) M).trans (Nat.le_ceil _)
  exact limit_print (hw.run h hc hm hcap hL) hl

end PathPrinting.Balls
