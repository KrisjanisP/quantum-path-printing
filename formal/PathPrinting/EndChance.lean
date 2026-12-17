module

public import PathPrinting.BandRun

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Flow GraphFlow Confidence BandTest

variable {V S : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
  {p : G.Walk x y} {γ u : ℝ} {a : V × V}

def stillTrue (p : G.Walk x y) : Set (Option (V × V)) :=
  {s | ∀ b, s = some b → truePair p b}

/-- Reject, keep the current bracket, or jump. In the last case
`u` is a common lower bound for width divided by bracket length. -/
inductive LastStep (p : G.Walk x y) (S : Type) (γ u : ℝ) (a : V × V) :
    PMF (Option (V × V)) → Prop
  | reject : LastStep p S γ u a (PMF.pure none)
  | keep : LastStep p S γ u a (PMF.pure (some a))
  | jump {q : G.Walk a.1 a.2} {N : Net V G.edgeSet} {F : G.edgeSet → ℝ}
      {f : V → ℝ} {T : BandTest V S} {μ : PMF (Option G.edgeSet)}
      {z w ε η t hat : ℝ} (hq : q.IsSubwalk p) (h : Bracket q N F f T μ w γ ε η)
      (hw : 64 ≤ w) (hs : 128*w ≤ t*hat) (hr : |hat-energy F| ≤ w/8)
      (hl : t*hat ≤ z) (hu : z ≤ (1-t)*hat) (hm : u*q.length ≤ w)
      (he : ε+η ≤ passageRate γ u) (m : ℕ) (s : S) (next : V → S) :
      LastStep p S γ u a (T.jump N μ z w (m+1) s next)

theorem LastStep.recover {law : PMF (Option (V × V))}
    (h : LastStep p S γ u a law) (ha : truePair p a) (hu : 0 ≤ u)
    (hc : (passageRate γ u)^2 ≤ 1) :
    (passageRate γ u)^2 ≤ chance law (stillTrue p) := by
  cases h with
  | reject =>
    have hn : none ∈ stillTrue p := by simp [stillTrue]
    rw [chance,PMF.toOuterMeasure_pure_apply]
    simpa [hn] using hc
  | keep =>
    have hm : some a ∈ stillTrue p := by
      rintro b hb
      exact Option.some.inj hb ▸ ha
    rw [chance,PMF.toOuterMeasure_pure_apply]
    simpa [hm] using hc
  | jump hq h hw hs hr hl hh hm he m s next =>
    apply (h.final_jump hw hs hr hl hh hu hm he m s next).trans
    apply chance_mono
    rintro _ ⟨b,hb,rfl⟩ c hc
    obtain rfl := Option.some.inj hc
    obtain ⟨q,hq',hl'⟩ := Ordered.segment hb
    exact ⟨q,hq'.trans hq,hl'⟩

end PathPrinting.Electrical
