module

public import PathPrinting.FirstScale
public import PathPrinting.Cuts

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Terminal

open SimpleGraph Slots Schedule
variable {V I : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {J K M T : ℕ}

def passes (e : Index J → ℝ) : Bool := decide (1/4 < reading e)

omit [Fintype V] in
theorem Ready.test {H : SimpleGraph V} {x y : V} {d W n : ℕ} {e : Index J → ℝ}
    (h : Ready H x y d W T n e) (ht : 0 < T) (hl : d ≤ T) :
    passes e = true ↔ H.Reachable x y := by
  rw [passes,decide_eq_true_eq]
  constructor
  · intro ht'
    by_contra hn
    linarith [(abs_lt.mp (h.2.2.1 hn)).2]
  · intro hr
    have hpos : (0:ℝ) < T := by exact_mod_cast ht
    have hh : (d:ℝ) ≤ T := by exact_mod_cast hl
    have hfrac : (1:ℝ)/2 ≤ T/((T:ℝ)+d) :=
      (le_div_iff₀ (by positivity : 0 < (T:ℝ)+d)).mpr (by linarith)
    linarith [(abs_lt.mp (h.2.1 hr)).1]

def rootGraphs (Q : CutPlan G) (σ : I → Q.Seeds) (i : I) :=
  G.deleteEdges (Q.cuts (σ i) 0 ∅)

def Tested (Q : CutPlan G) (σ : I → Q.Seeds) (c : V → ℕ) (T n : ℕ)
    (e : I → Index J → ℝ) : Prop :=
  ∀ i, (∃ j, first (e i) (1/128) = some j) ∧ (passes (e i) = true ↔ Q.rootOK (σ i)) ∧
    (powers n (e i) : ℝ) ≤ n * 2304 * Real.sqrt ((T:ℝ)*volume G Q.source c)

/-- For a fixed word of independent or correlated cut seeds, test each
root with its own streams. The good event covers even the disconnected
roots. It can therefore be restricted to the attempted prefix. -/
theorem root_test [Fintype I] [Nonempty I] (hQ : Q.Valid) (hne : Q.source ≠ Q.target)
    (σ : I → Q.Seeds) (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hports : ∀ v, ports G v ≤ c v)
    (ht : 0 < T) (hl : Q.route.length ≤ T) (hu : T ≤ 8*K)
    (hw : volume G Q.source c ≤ M) (δ : ℝ) (hδ : 0 < δ) :
    let J := clockCap K M
    let n := trials I J δ
    (law (rootGraphs Q σ) Q.source Q.target c (fun _ => T) J).real
      {ω | ¬ Tested Q σ c T n (reports n ω)} ≤ δ := by
  intro J n
  have hm := (volume_pos G Q.source hc).trans hw
  have h := family hQ.forest Q.route hQ.path hne (rootGraphs Q σ)
    (fun _ => G.deleteEdges_le _) c hc hports (fun _ => T) (fun _ => ht)
    J (fun _ => clock_enough (by omega) hm hu hw) δ hδ
  apply (MeasureTheory.measureReal_mono ?_).trans h
  intro ω hbad hg
  exact hbad (fun i => ⟨(hg i).1,(hg i).test ht hl,(hg i).2.2.2⟩)

end PathPrinting.Forest.Terminal
