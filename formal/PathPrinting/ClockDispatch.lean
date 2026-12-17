module

public import PathPrinting.ClockOffice
public import PathPrinting.PlanPricing
public import PathPrinting.Dispatch

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph
variable {V X : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a d m u : ℕ}

/-- Compile in the restricted instruction family first. Changing only
the proof field afterwards leaves even unused table entries restricted. -/
theorem Narrow.restricted {q : Paid X} {P S : Pricing}
    (h : Narrow V q u d P) (l : Lowering V P S)
    (f : ∀ X μ w, S X μ w → Pulse V X μ w) (hu : 1 ≤ u)
    (hv : Fintype.card V ≤ 2^u) (hm : m < 2^(400*u)) :
    ∃ B : Plan (Pulse V) (Option X) ((d+802)*u),
      B.Fast (q.timeout m) m ∧ ∀ z, (B.step z).Allowed S := by
  obtain ⟨t,W,hl,hc,hw⟩ := h
  have hr := Recipe.localPlan_of (d := d*u) hl ⟨W,hc,hw m hm⟩
  obtain ⟨he,hb,hz,hs⟩ := l.pulse_space hr.1 hr.2.2 hu hv hm
  obtain ⟨B,hB⟩ := positive_plan (fun _ _ _ ok => (f _ _ _ ok).positive) hs hb hz
  rw [he,hr.2.1] at hB
  rw [Nat.add_mul]
  exact ⟨B.relax f,hB.relax f,B.relax_allowed f⟩

def Dispatch.Addressed (r : Dispatch V a) (p : G.Walk s t) (c : V → ℕ) :=
  ∀ x m z b, ((r.table x m z).step b).Allowed (clockPrice p (a+5) c (savedScale x))

theorem clock_dispatcher (hr : G.Reachable s t) (a : ℕ) (c : V → ℕ)
    (hn : 2 ≤ Fintype.card V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    ∃ r : Dispatch V a, r.Realizes hr c ∧ r.Addressed (Classical.choice hr) c := by
  have h := fun x => stream_clocks a c hr hn ha x
  unfold NarrowHead at h
  choose f hf he using h
  let S := fun x : StreamState V a => clockPrice (Classical.choice hr) (a+5) c (savedScale x)
  have hp (x : StreamState V a) (m : Fin (budgetRange V)) (z : ChoiceAt x) :
      ∃ B : TickPlan V a, B.Fast ((f x z).timeout m.val) m.val ∧ ∀ b, (B.step b).Allowed (S x) := by
    have l : Lowering V (Packet V (S x)) (S x) := ⟨fun _ _ _ h => h⟩
    have forget (Y μ w) (ok : S x Y μ w) : Pulse V Y μ w := by
      obtain ⟨z⟩ := ok
      exact z.pulse
    have hw := (hf x z).restricted l forget (by omega) (Nat.le_pow_clog (by decide) _) m.isLt
    rw [show a+11002+802 = a+11804 by omega] at hw
    exact hw
  choose table ht using hp
  exact ⟨⟨table⟩,fun x => ⟨f x,he x,fun m z => (ht x m z).1⟩,fun x m z => (ht x m z).2⟩

end PathPrinting.Forest
