module

public import PathPrinting.Rows
public import PathPrinting.Readings
public import PathPrinting.Joint

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open SimpleGraph Slots Schedule MeasureTheory
open scoped PathPrinting.GraphFlow
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

def Hits (k : ℕ) (ω : Q.Draws) : Prop :=
  ∀ r, ∃ t < k, ω r t ∈ Q.desired r

theorem split_correct (hQ : Q.Valid) (est : Q.Estimates) (ha : Q.Accurate est)
    (i : Q.Clock) (hi : Q.Ready i) (k : ℕ) (ω : Q.Draws) (hh : Q.Hits k ω)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (hx : G.Reachable Q.root x)
    (hpos : 0 < p.length) :
    GoodSplit p (Q.splitAt est ω k i x y) := by
  let j := Q.scaleAt est i x y
  obtain ⟨hl,hu⟩ := Q.scale_correct hQ est ha i hi p hp hx hpos
  have hr : Q.Relevant i j p := ⟨hx,hp,hpos,hi,hl,hu⟩
  obtain ⟨t,ht,hm⟩ := hh (i,j,x,y)
  have he : ω (i,j,x,y) t ∈ middleEvent p := hm p hr
  apply retry_spec _ (middleEvent p) (GoodSplit p) (by simp [GoodSplit]) _ _ _ ⟨t,ht,he⟩
  exact consider_spec hQ.acyclic p hp hpos _ (net_ok G) _
    (fun e v => Q.present_correct hQ est ha i hi (some e) x v hx)
    _ (Q.sides_correct hQ est ha i hi p hp hx hpos)

theorem bisect_correct (hQ : Q.Valid) (est : Q.Estimates) (ha : Q.Accurate est)
    (i : Q.Clock) (hi : Q.Ready i) (k : ℕ) (ω : Q.Draws) (hh : Q.Hits k ω)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (hx : G.Reachable Q.root x) :
    bisect Q.P (Q.hit est i) (fun _ => Q.splitAt est ω k i)
      (7*(Nat.log 2 (Fintype.card V)+1)) x y = scan Q.P p := by
  have hreach {a b} {w : G.Walk a b} (hw : w.IsSubwalk p) : G.Reachable Q.root a := by
    obtain ⟨l,_,_⟩ := hw
    exact hx.trans l.reachable
  apply first_cut hQ.acyclic p hp _ _ _ _ hp.length_lt.le
  · intro a b w hw
    rw [hit,Bool.not_eq_false']
    exact Q.present_correct hQ est ha i hi none a b (hreach hw)
  · intro _ _ a b w hw ht
    apply Q.split_correct hQ est ha i hi k ω hh w (Walk.isPath_of_isSubwalk hw hp)
      (hreach hw)
    have hn : ¬ (Q.remove none).Reachable a b := by
      intro hc
      have he := (Q.present_correct hQ est ha i hi none a b (hreach hw)).2 hc
      simp [hit,he] at ht
    cases w with
    | nil => exact (hn Reachable.rfl).elim
    | cons => simp

/-- A simultaneous statement about all endpoint pairs in the root component.
The benchmark path appears only in the conclusion. -/
def Success (k : ℕ) (est : Q.Estimates) (ω : Q.Draws) : Prop :=
  ∃ i : Q.Clock, Q.stop est = some i ∧
    Q.volume ≤ (tick i:ℝ)^2 / Q.H ∧ (tick i:ℝ)^2 / Q.H ≤ 1024 * Q.volume ∧
    ∀ ⦃x y⦄ (p : G.Walk x y), p.IsPath → G.Reachable Q.root x →
      Q.answer est ω k x y = some (i,scan Q.P p)

theorem success (hQ : Q.Valid) (k : ℕ) (est : Q.Estimates) (ω : Q.Draws)
    (ha : Q.Accurate est) (hh : Q.Hits k ω) : Q.Success k est ω := by
  obtain ⟨i,hs,hi,hl,hu⟩ := Q.calibrate hQ est ha
  refine ⟨i,hs,hl,hu,?_⟩
  intro x y p hp hx
  rw [answer,hs,Option.map_some,Q.bisect_correct hQ est ha i hi k ω hh p hp hx]

variable [MeasurableSpace (Option G.edgeSet)] [MeasurableSingletonClass (Option G.edgeSet)]

/-- Joint law of the potential measurements. One stream per probe,
indexed without the sought path, including every possible selected clock. -/
def experiment :=
  (Confidence.batch Q.mean Q.mean_range).prod
    (Measure.infinitePi (fun a => Measure.infinitePi (fun _ : ℕ => (Q.pmf a).toMeasure)))

instance experiment_probability : IsProbabilityMeasure Q.experiment := by
  unfold experiment
  infer_instance

/-- First qualifying edge with finite walk precision, empirical stopping,
and repeated categorical draws. No exact connectivity or length oracle. -/
theorem failure_le (hQ : Q.Valid) (n k : ℕ) (η : ℝ)
    (hn : 0 < n) (hη : 0 < η) (hlog : Real.log (2/η) ≤ 2*(n:ℝ)*(1/65536)^2) :
    Q.experiment.real {u | ¬ Q.Success k (Confidence.estimate n u.1) u.2} ≤
      Fintype.card Q.Test * η + Fintype.card Q.Row * (93/100:ℝ)^k := by
  have h := Confidence.joint_spec Q.mean Q.mean Q.mean_range (1/65536) 0 η n hn
    (by norm_num) hη (by simp) hlog (fun a => (Q.pmf a).toMeasure)
    Q.desired (fun a => (Q.desired a).toFinite.measurableSet) k
    (Q.row_mass hQ) (Q.Success k) (fun est ω ha hh =>
      Q.success hQ k est ω (by simpa only [Accurate,add_zero] using ha) hh)
  rw [show (1:ℝ)-7/100 = 93/100 by norm_num] at h
  exact h

end PathPrinting.Forest.Search
