module

public import PathPrinting.ReadCode
public import PathPrinting.Lookup
public import PathPrinting.Combine

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open SimpleGraph Hash Direction Schedule MeasureTheory
open scoped PathPrinting.GraphFlow
variable {V : Type} [Fintype V] {G K J D : SimpleGraph V} (Q : Search K)
  {r L : ℕ} {x t u v : V}

/-- Cost and correctness of encoding after volume estimation. A full
table is used to couple all possible questions. The read strategy is
charged for the path taken through that table. -/
theorem measured_encode (hQ : Q.Valid) (f : V ↪ Bits r) (u v : V)
    (hu : K.Reachable Q.root u) (τ : Fin L → Seed r) (hL : 0 < L)
    (hw : (region f Q.c K Q.root u v).Works τ)
    (J : SimpleGraph V) (hJ : J ≤ K) (U B : ℕ)
    (hU : (∑ z ∈ zone K Q.root, Q.c z) ≤ U)
    (hU' : U ≤ 1024*(∑ z ∈ zone K Q.root, Q.c z))
    (hB : (∑ z ∈ zone J Q.root, Q.c z) ≤ B)
    (hB' : B ≤ 1024*(∑ z ∈ zone J Q.root, Q.c z))
    (δ : ℝ) (hδ : 0 < δ) :
    let n := Q.labelTrials (TagId r L) r δ
    let j := widthExp r (64*U)
    let cost := fun e : Q.Reports (TagId r L) r => 3*L*Q.most n e
    Q.Reads (TagId r L) r n (fun e => encode j U B (Q.replies e)) cost ∧
      (∀ e, cost e ≤ 3*L*((r+1)*(n*(156*tick Q.K)))) ∧
      (Q.labelLaw (Q.tagTask f u v τ j)).real {ω |
        let e := Confidence.estimate n ω
        ¬ (Q.Encodes f u v τ J U B n e ∧ (cost e:ℝ) ≤ (3*L:ℕ)*Q.labelBudget r n)} ≤ δ := by
  refine ⟨Q.read_encode _ _ _ _ _,fun e => Nat.mul_le_mul_left _ (Q.most_cap _ e),?_⟩
  apply (measureReal_mono ?_).trans
    (Q.encode_failure hQ f u v hu τ hL hw J hJ U B hU hU' hB hB' δ hδ)
  intro ω hbad hg
  apply hbad
  refine ⟨hg,?_⟩
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Q.most_le _ _ _ hg.1) (by positivity)

def Recovered (G D : SimpleGraph V) (t : V) (f : V ↪ Bits r) (τ : Fin L → Seed r)
    (a : Code r L) (m n k : ℕ) (e : Q.Reports Unit r) (w : Q.Observations k)
    (ω : Q.Samples) : Prop :=
  let destination := unrank f (Q.result e ())
  Q.ReadOK f τ a m e ∧ Q.OnTime n k w ω ∧
    (Q.most m e:ℝ) ≤ Q.labelBudget r m ∧
    ∀ q : G.Walk Q.root t, q.IsPath →
      ∃ i : Q.Clock, destination.bind (Q.run w ω Q.root) = some (i,scan (outside D) q)

/-- A fresh lookup followed by a fresh first-edge query. The pin is
the current vertex, which may have changed since encoding. The terminal
need not be reachable from it in the checkpoint graph. -/
theorem measured_replay [MeasurableSpace (Option K.edgeSet)]
    [MeasurableSingletonClass (Option K.edgeSet)]
    (hG : G.IsAcyclic) (hK : K ≤ G) (hJ : J ≤ K) (hD : D ≤ J)
    (h : ExitAt G J x t u v) (hQ : Q.Valid) (hx : J.Reachable x Q.root)
    (hP : Q.P = outside D) (f : V ↪ Bits r) (τ : Fin L → Seed r)
    {j : Fin (r+1)} {d U B : ℕ} (a : Code r L)
    (ha : (region f Q.c K x u v).Certified τ j d U B a)
    (δ : ℝ) (hδ : 0 < δ) :
    let k := Q.freshDraws δ
    let n := Q.freshTrials δ
    let m := Q.labelTrials Unit r δ
    Q.Reads Unit r m (fun e => unrank f (Q.result e ())) (Q.most m) ∧
      (∀ z, Q.Strategy n k (fun w ω => Q.run w ω Q.root z) (fun w _ => Q.charge n k w)) ∧
      ((Q.labelLaw (Q.lookupTask f τ a)).prod (Q.freshLaw k)).real
        {w | ¬ Q.Recovered G D t f τ a m n k (Confidence.estimate m w.1)
          (Confidence.estimate n w.2.1) w.2.2} ≤ 2*δ := by
  refine ⟨Reads.map Q (Q.read_most _ ()) (unrank f),Q.run_strategy _ _ Q.root,?_⟩
  rw [two_mul]
  apply Confidence.combine (Q.labelLaw (Q.lookupTask f τ a)) (Q.freshLaw (Q.freshDraws δ)) _ _
    (fun e w => Q.Recovered G D t f τ a (Q.labelTrials Unit r δ) (Q.freshTrials δ)
      (Q.freshDraws δ) (Confidence.estimate (Q.labelTrials Unit r δ) e)
        (Confidence.estimate (Q.freshTrials δ) w.1) w.2)
    _ _ (Q.lookup_failure hQ f τ a δ hδ)
    (Q.replay_failure f hG hK hJ hD h hQ (hx.mono hJ).symm hP τ a ha δ hδ)
  intro e w he hw
  exact ⟨he,hw.1,Q.most_le _ _ _ he.1,hw.2 Q.root hx _ he.2⟩

end PathPrinting.Forest.Search
