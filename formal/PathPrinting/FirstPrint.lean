module

public import PathPrinting.Passes
public import PathPrinting.ReplayStack
public import PathPrinting.ExactCalls
public import PathPrinting.Rehearse

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash SeedWalk
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {r L : ℕ}

namespace CutPlan

variable {Q : CutPlan G} (f : V ↪ Bits r) (c : V → ℕ) (T : ℕ)

/-- Every exact rehearsal at an earlier root survivor stops silently at
the entrance whose charge would overflow the counter. -/
def Rejects (σ : Q.Seeds) (τ : Fin L → Seed r) : Prop :=
  let B := Q.N^12*T
  Q.rootOK σ → Q.Safe σ ∧ Q.Tagged σ f c τ ∧
    ∀ R : Answers V r L, R.Correct σ f c τ →
      let C := R.calls σ f
      ∃ b us vs rest, Q.Visits σ 0 Q.route (us ++ b.visit ++ rest) ∧
        C.Run (Q.start r L) b vs us ∧
        C.Guarded B false (Q.start r L) 0 b (Calls.charge Q us) [] us ∧
        Calls.charge Q us ≤ B ∧ B < Calls.charge Q us + Calls.charge Q b.visit ∧
        C.guardStep B false b (Calls.charge Q us) = none ∧ b.phase = .enter

/-- Different admissible component answers can be used on the two
passes. Both guard traces terminate at the same counter value. -/
def Prints (σ : Q.Seeds) (τ : Fin L → Seed r) : Prop :=
  let B := Q.N^12*T
  Q.Viable σ f c τ T ∧ (Answers.ideal f c τ).Correct σ f c τ ∧
    ∀ R D : Answers V r L, R.Correct σ f c τ → D.Correct σ f c τ →
      ∃ out us vs,
        (R.calls σ f).Guarded B false (Q.start r L) 0 (Q.stop r L) (Q.fullCounter σ) [] us ∧
        (D.calls σ f).Guarded B true (Q.start r L) 0 (Q.stop r L) (Q.fullCounter σ) out vs ∧
        Q.source :: out = Q.route.support ∧ Q.Visits σ 0 Q.route us ∧ Q.Visits σ 0 Q.route vs

variable {A : Type} {k : ℕ} (cut : A → Q.Seeds) (tag : A → Fin L → Seed r)

def FirstPrint (w : Fin k → A) : Prop :=
  ∃ j, (∀ i < j, Rejects f c T (cut (w i)) (tag (w i))) ∧
    Prints f c T (cut (w j)) (tag (w j))

theorem first_print (hQ : Q.Valid) (hm : Q.h Q.m = 1) (hc : ∀ z, 1 ≤ c z)
    {w : Fin k → A}
    (h : Reliable {a | Q.Accepts (cut a) T} {a | Q.Unsafe (cut a) f c (tag a)} w) :
    FirstPrint f c T cut tag w := by
  obtain ⟨j,hj,hprev,hgood⟩ := h
  have hg (i) (hi : i ≤ j) (hr : Q.rootOK (cut (w i))) :
      Q.Safe (cut (w i)) ∧ Q.Tagged (cut (w i)) f c (tag (w i)) :=
    ⟨by_contra fun hn => hgood i hi ⟨hr,.inl hn⟩,by_contra fun hn => hgood i hi ⟨hr,.inr hn⟩⟩
  refine ⟨j,?_,?_⟩
  · intro i hi hr
    obtain ⟨hs,ht⟩ := hg i hi.le hr
    have hb : Q.N^12*T < Q.fullCounter (cut (w i)) :=
      lt_of_not_ge fun hle => hprev i hi ⟨hr,hle⟩
    exact ⟨hs,ht,fun _ hR => (hR.exact hQ hr hc ht).reject hQ hr hs hm _ hb⟩
  · obtain ⟨hr,hb⟩ := hj
    obtain ⟨hs,ht⟩ := hg j le_rfl hr
    exact ⟨⟨hr,hs,ht,hb⟩,Answers.ideal_correct hQ _ _ _ _,fun _ _ hR hD =>
      (hR.exact hQ hr hc ht).pair (hD.exact hQ hr hc ht) hQ hr hs hm _ hb⟩

def printFailure [Fintype A] (k : ℕ) :=
  chance {w : Fin k → A | ¬ FirstPrint f c T cut tag w}

end CutPlan

/-- Forest controller correctness under exact root tests and component
answers at a supplied scale. The probability here is over the hash tapes.
No clock, gate or measurement error bound is included. -/
theorem print_for (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath) (T a : ℕ)
    (hT : 0 < T) (hl : p.length ≤ T) (hu : T ≤ 8*p.length)
    (hn : a+20 ≤ Nat.clog 2 (Fintype.card V))
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (f : V ↪ Bits (Direction.width (Fintype.card V))) :
    let n := Fintype.card V
    let Q := scheme p T (a+3)
    let u := halfSeed n
    let w := Direction.side n
    let r := Direction.width n
    let Ω := Q.CutTape × DirectionTape n (a+3)
    ∀ (e : Torus u ≃ Seed Q.r × Bits (2*u-(3*Q.r-1)))
      (g : Torus w ≃ Seed r × Bits (2*w-(3*r-1))),
      CutPlan.printFailure (Q := Q) f c T (fun ω : Ω => seeds e ω.1)
        (fun ω => seeds g ω.2) (attempts n a) ≤ 1/(n:ℝ)^a := by
  intro n Q u w r Ω e g
  obtain ⟨hQ,hm,_⟩ := scheme_spec hG p hp T (a+3) hl hu (by omega)
  have h := rehearse_for hG p hp T a hT hl hu hn c hc hw f e g
  let _ : MeasurableSpace (Fin (attempts n a) → Ω) := ⊤
  apply (MeasureTheory.measureReal_mono ?_).trans h
  intro draw he hr
  exact he (CutPlan.first_print f c T _ _ hQ hm hc hr)


theorem print_tapes (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath) (T a : ℕ)
    (hT : 0 < T) (hl : p.length ≤ T) (hu : T ≤ 8*p.length)
    (hn : a+20 ≤ Nat.clog 2 (Fintype.card V))
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (f : V ↪ Bits (Direction.width (Fintype.card V))) :
    let n := Fintype.card V
    let Q := scheme p T (a+3)
    let u := halfSeed n
    let w := Direction.side n
    let r := Direction.width n
    let Ω := Q.CutTape × DirectionTape n (a+3)
    ∃ (e : Torus u ≃ Seed Q.r × Bits (2*u-(3*Q.r-1)))
      (g : Torus w ≃ Seed r × Bits (2*w-(3*r-1))),
      CutPlan.printFailure (Q := Q) f c T (fun ω : Ω => seeds e ω.1)
        (fun ω => seeds g ω.2) (attempts n a) ≤ 1/(n:ℝ)^a := by
  intro n Q u w r Ω
  obtain ⟨e,g,_⟩ := rehearse hG p hp T a hT hl hu hn c hc hw f
  exact ⟨e,g,print_for hG p hp T a hT hl hu hn c hc hw f e g⟩

end PathPrinting.Forest
