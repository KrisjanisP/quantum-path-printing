module

public import PathPrinting.FirstPrint
public import PathPrinting.StartStage
public import PathPrinting.PolyCost

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash Direction Terminal MeasureTheory
variable {V A : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {k r L J : ℕ} (f : V ↪ Bits r) (c : V → ℕ) (T a : ℕ)

/-- Every prefix, including rehearsal cutoffs, passes the storage
checks and has the source-component bound on weighted query load. -/
def Protected (σ : Q.Seeds) (τ : Fin L → Seed r) : Prop :=
  let n := Fintype.card V
  let B := Q.N^12*T
  ∀ R : Answers V r L, R.Correct σ f c τ →
    let C := R.calls σ f
    ∀ {write b m out ts}, C.Guarded B write (Q.start r L) 0 b m out ts →
      C.Bounded (memory n a) B write (Q.start r L) 0 b m out ts ∧
      C.passLoad σ c b ts ≤ passRate n * Real.sqrt ((Q.route.length:ℝ)*Terminal.volume G Q.source c)

variable (cut : A → Q.Seeds) (tag : A → Fin L → Seed r)

/-- The first accepted trial is selected by the measured root answers
and guarded rehearsals. The success event also checks unused root
replies, but only earlier measured survivors need a rehearsal. -/
def Outcome (w : Fin k → A) (n : ℕ) (e : Fin k → Schedule.Index J → ℝ) : Prop :=
  Tested Q (fun i => cut (w i)) c T n e ∧
  ∃ j, (∀ i < j, passes (e i) = true →
      Rejects f c T (cut (w i)) (tag (w i)) ∧ Protected f c T a (cut (w i)) (tag (w i))) ∧
    passes (e j) = true ∧ Prints f c T (cut (w j)) (tag (w j)) ∧
      Protected f c T a (cut (w j)) (tag (w j))

def wordRisk (J : ℕ) (δ : ℝ) (w : Fin k → A) :=
  let n := Terminal.trials (Fin k) J δ
  (law (rootGraphs Q (fun i => cut (w i))) Q.source Q.target c (fun _ => T) J).real
    {ω | ¬ Outcome f c T a cut tag w n (reports n ω)}

variable {f c T a cut tag}

theorem wordRisk_le {K M : ℕ} (hk : 0 < k) (hQ : Q.Valid) (hne : Q.source ≠ Q.target)
    (hc : ∀ v, 1 ≤ c v) (hports : ∀ v, ports G v ≤ c v)
    (ht : 0 < T) (hl : Q.route.length ≤ T) (hu : T ≤ 8*K)
    (hw : Terminal.volume G Q.source c ≤ M) (δ : ℝ) (hδ : 0 < δ)
    (guard : ∀ {σ : Q.Seeds} {τ : Fin L → Seed r},
      Q.rootOK σ → Q.Safe σ → Q.Tagged σ f c τ → Protected f c T a σ τ)
    (w : Fin k → A) (h : FirstPrint f c T cut tag w) :
    wordRisk f c T a cut tag (clockCap K M) δ w ≤ δ := by
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨j,hprev,hprint⟩ := h
  apply (measureReal_mono ?_).trans (root_test hQ hne (fun i => cut (w i)) c hc hports
    ht hl hu hw δ hδ)
  intro ω hbad hg
  obtain ⟨hr,hs,hτ,_⟩ := hprint.1
  refine hbad ⟨hg,j,?_,(hg j).2.1.mpr hr,hprint,guard hr hs hτ⟩
  intro i hi htest
  have hr' := (hg i).2.1.mp htest
  obtain ⟨hs',hτ',_⟩ := hprev i hi hr'
  exact ⟨hprev i hi,guard hr' hs' hτ'⟩

/-- Uniform seed words, followed by measurement streams drawn for
the actual filters in that word. -/
theorem roots_le [Fintype A] [Nonempty A] {K M : ℕ} (hk : 0 < k)
    (hQ : Q.Valid) (hne : Q.source ≠ Q.target)
    (hc : ∀ v, 1 ≤ c v) (hports : ∀ v, ports G v ≤ c v)
    (ht : 0 < T) (hl : Q.route.length ≤ T) (hu : T ≤ 8*K)
    (hw : Terminal.volume G Q.source c ≤ M) (δ : ℝ) (hδ : 0 < δ)
    (guard : ∀ {σ : Q.Seeds} {τ : Fin L → Seed r},
      Q.rootOK σ → Q.Safe σ → Q.Tagged σ f c τ → Protected f c T a σ τ)
    {ε : ℝ} (h : printFailure f c T cut tag k ≤ ε) :
    SeedWalk.avg (fun w : Fin k → A => wordRisk f c T a cut tag (clockCap K M) δ w) ≤ ε + δ := by
  apply Confidence.avg_le (FirstPrint f c T cut tag) _ _ _ h hδ.le
  · intro w
    unfold wordRisk
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp [Measure.real])
  · exact wordRisk_le hk hQ hne hc hports ht hl hu hw δ hδ guard

end PathPrinting.Forest.CutPlan
