module

public import PathPrinting.FiniteTrial
public import PathPrinting.Paid
public import PathPrinting.StartBudget

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Terminal

open SimpleGraph Slots Schedule Confidence MeasureTheory
open scoped PathPrinting.GraphFlow Classical
variable {V I A : Type} [Fintype V] [Fintype I]

omit [Fintype I] in
theorem reports_pad (n J : ℕ) (ω : I × Index J → ℕ → Bool) :
    reports n (padSlots false (takeSlots n ω)) = reports n ω := by
  funext i j
  exact congrFun (estimate_pad n ω) (i,j)

def probeCall (H : I → SimpleGraph V) (s t : V) (c : V → ℕ)
    (h : I → ℕ) (J n : ℕ) (f : (I → Index J → ℝ) → A × ℕ) : Paid A :=
  finiteLaw (law H s t c h J) (measurable_takeSlots (I := I × Index J) n)
    (fun data => f (reports n (padSlots false data)))

theorem probeCall_event (H : I → SimpleGraph V) (s t : V) (c : V → ℕ)
    (h : I → ℕ) (J n : ℕ) (f : (I → Index J → ℝ) → A × ℕ)
    (P : A × ℕ → Prop) :
    miss (probeCall H s t c h J n f) P =
      (law H s t c h J).real {ω | ¬ P (f (reports n ω))} := by
  unfold miss probeCall
  rw [finiteLaw_event]
  unfold Measure.real
  congr 2
  ext ω
  simp only [Set.mem_ofPred_eq, reports_pad]

theorem probeCall_support (H : I → SimpleGraph V) (s t : V) (c : V → ℕ)
    (h : I → ℕ) (J n : ℕ) (f : (I → Index J → ℝ) → A × ℕ)
    {z : A × ℕ} (hz : z ∈ (probeCall H s t c h J n f).support) :
    ∃ ω, f (reports n ω) = z := by
  unfold probeCall at hz
  obtain ⟨ω, hw⟩ := finiteLaw_support _ _ _ hz
  refine ⟨ω, ?_⟩
  simpa only [reports_pad] using hw

def scaleCall (G : SimpleGraph V) (s t : V) (c : V → ℕ)
    (K M : ℕ) (δ : ℝ) : Paid ℕ :=
  let J := clockCap K M
  let n := trials (Scales K) J δ
  probeCall (fun _ : Scales K => G) s t c dyadic J n (fun e => (choose e, cost n e))

theorem scaleCall_good {G : SimpleGraph V} {s t : V} {K M : ℕ}
    (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath) (hne : s ≠ t)
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hports : ∀ v, ports G v ≤ c v)
    (hk : p.length ≤ K) (hw : volume G s c ≤ M) (δ : ℝ) (hδ : 0 < δ) :
    let n := trials (Scales K) (clockCap K M) δ
    Paid.Meets (scaleCall G s t c K M δ)
      (fun T => 0 < T ∧ p.length ≤ T ∧ T ≤ 8*p.length ∧ T ≤ 8*K)
      ((scaleCap K+1:ℕ)*((n:ℝ)*2304)*Real.sqrt (4*p.length*volume G s c)) δ := by
  dsimp only
  unfold Paid.Meets scaleCall
  rw [probeCall_event]
  apply (measureReal_mono ?_).trans (first_scale hG p hp hne c hc hports hk hw δ hδ)
  intro ω hbad hg
  have hd : 0 < p.length := by cases p <;> simp_all
  exact hbad ⟨⟨hd.trans_le hg.2.2.2.1,hg.2.2.2.1,hg.2.2.2.2.1,hg.2.2.2.2.2.1⟩,
    hg.2.2.2.2.2.2⟩

theorem scaleCall_cap (G : SimpleGraph V) (s t : V) (c : V → ℕ)
    (K M : ℕ) (δ : ℝ) :
    let J := clockCap K M
    let n := trials (Scales K) J δ
    Paid.Bound (scaleCall G s t c K M δ) ((scaleCap K+1)*(n*(72*tick J))) := by
  intro J n z hz
  unfold scaleCall at hz
  obtain ⟨ω, rfl⟩ := probeCall_support _ _ _ _ _ _ _ _ hz
  dsimp only [cost, J, n]
  exact prefixWork_le _ _ _ (fun i => powers_cap _ _)

def rootCall {G : SimpleGraph V} {k : ℕ} (Q : CutPlan G) (σ : Fin k → Q.Seeds)
    (c : V → ℕ) (T K M : ℕ) (δ : ℝ) : Paid (Fin k → Bool) :=
  let J := clockCap K M
  let n := trials (Fin k) J δ
  probeCall (rootGraphs Q σ) Q.source Q.target c (fun _ => T) J n
    (fun e => (fun i => passes (e i), ∑ i, powers n (e i)))

theorem rootCall_good {G : SimpleGraph V} {Q : CutPlan G} {k T K M : ℕ} [NeZero k]
    (hQ : Q.Valid) (hne : Q.source ≠ Q.target)
    (σ : Fin k → Q.Seeds) (c : V → ℕ) (hc : ∀ v, 1 ≤ c v)
    (hports : ∀ v, ports G v ≤ c v) (ht : 0 < T) (hl : Q.route.length ≤ T)
    (hu : T ≤ 8*K) (hw : volume G Q.source c ≤ M) (δ : ℝ) (hδ : 0 < δ) :
    let n := trials (Fin k) (clockCap K M) δ
    Paid.Meets (rootCall Q σ c T K M δ)
      (fun z => ∀ i, z i = true ↔ Q.rootOK (σ i))
      ((k:ℝ)*(n*2304*Real.sqrt ((T:ℝ)*volume G Q.source c))) δ := by
  dsimp only
  unfold Paid.Meets rootCall
  rw [probeCall_event]
  apply (measureReal_mono ?_).trans (root_test hQ hne σ c hc hports ht hl hu hw δ hδ)
  intro ω hbad hg
  apply hbad
  refine ⟨fun i => (hg i).2.1, ?_⟩
  simp only [Nat.cast_sum]
  calc
    _ ≤ ∑ _i : Fin k, (_ : ℝ) := Finset.sum_le_sum (fun i _ => (hg i).2.2)
    _ = _ := by simp

theorem rootCall_cap {G : SimpleGraph V} {k : ℕ} (Q : CutPlan G)
    (σ : Fin k → Q.Seeds) (c : V → ℕ) (T K M : ℕ) (δ : ℝ) :
    let J := clockCap K M
    let n := trials (Fin k) J δ
    Paid.Bound (rootCall Q σ c T K M δ) (k*(n*(72*tick J))) := by
  intro J n z hz
  unfold rootCall at hz
  obtain ⟨ω, rfl⟩ := probeCall_support _ _ _ _ _ _ _ _ hz
  calc
    _ ≤ ∑ _i : Fin k, n*(72*tick J) :=
      Finset.sum_le_sum (fun i _ => powers_cap _ _)
    _ = _ := by simp

end PathPrinting.Forest.Terminal
