module

public import PathPrinting.Member
public import PathPrinting.Volumes
public import PathPrinting.Amplify

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Slots Schedule MeasureTheory
open scoped PathPrinting.GraphFlow
variable {V I : Type} [Fintype V] {G : SimpleGraph V} {r : ℕ}

/-- A change of pin and an optional further edge deletion, followed by
a threshold search on the vertex label. -/
structure LabelTask (V : Type) (r : ℕ) where
  F : SimpleGraph V
  pin : V
  label : V → Fin (2^r)
  target : Set V

namespace Search
variable (Q : Search G)

def Supported (q : LabelTask V r) := q.F ≤ G ∧ G.Reachable Q.root q.pin

abbrev LabelSlot (I : Type) (r : ℕ) := I × MemberIndex Q.K r
abbrev Reports (I : Type) (r : ℕ) := Q.LabelSlot I r → ℝ

def labelMean (T : I → LabelTask V r) (s : Q.LabelSlot I r) : ℝ :=
  let q := T s.1
  memberTable (Q.one G Q.root) (Q.one q.F q.pin) Q.H q.label q.target ComponentTest.prob s.2

def labelIdeal (T : I → LabelTask V r) (s : Q.LabelSlot I r) : ℝ :=
  let q := T s.1
  memberTable (Q.one G Q.root) (Q.one q.F q.pin) Q.H q.label q.target ComponentTest.ideal s.2

lemma label_range (T : I → LabelTask V r) (s : Q.LabelSlot I r) :
    Q.labelMean T s ∈ Set.Icc (0:ℝ) 1 :=
  member_range _ _ _ _ _ _

lemma label_bias (T : I → LabelTask V r) (s : Q.LabelSlot I r) :
    |Q.labelMean T s - Q.labelIdeal T s| ≤ 1/1024 := by
  rcases s with ⟨i,j | ⟨k,l⟩⟩ <;> exact ComponentTest.bias _ _ _ _

def response (e : Q.Reports I r) (i : I) := memberAnswer (fun j => e (i,j))

def result (e : Q.Reports I r) (i : I) := (Q.response e i).bind Prod.snd

def labelBudget (r n : ℕ) : ℝ :=
  (((r+1)*n*156 : ℕ):ℝ) * 32 * Real.sqrt (Q.H*Q.volume)

def LabelsReady (T : I → LabelTask V r) (n : ℕ) (e : Q.Reports I r) : Prop :=
  ∀ i, ∃ k : Q.Clock, Q.response e i = some (k,Q.result e i) ∧
    (∑ z ∈ zone G Q.root, Q.c z) ≤ Q.upper k ∧
    Q.upper k ≤ 1024 * (∑ z ∈ zone G Q.root, Q.c z) ∧
    LabelResult (T i).label (fun z => z ∈ (T i).target ∧ (T i).F.Reachable (T i).pin z)
      (Q.result e i) ∧
    (memberWork r n k:ℝ) ≤ Q.labelBudget r n

lemma member_budget (n : ℕ) (i : Q.Clock)
    (hu : (tick i:ℝ)^2 / Q.H ≤ 1024 * Q.volume) (r : ℕ) :
    (memberWork r n i:ℝ) ≤ Q.labelBudget r n := by
  have hH : (0:ℝ) < Q.H := by exact_mod_cast Q.H_pos
  have hsq : (tick i : ℝ)^2 ≤ 1024 * (Q.H * Q.volume) := by
    nlinarith [(div_le_iff₀ hH).mp hu]
  have hv : 0 ≤ Q.H * Q.volume := by nlinarith [sq_nonneg (tick i:ℝ)]
  have ht : (tick i:ℝ) ≤ 32 * Real.sqrt (Q.H*Q.volume) := by
    nlinarith [Real.sq_sqrt hv,Real.sqrt_nonneg (Q.H*Q.volume)]
  have h : memberWork r n i ≤ (r+1)*n*156*tick i := by
    apply (member_work_le _ _ _).trans
    exact le_of_eq (by ring)
  unfold labelBudget
  rw [mul_assoc]
  exact (show (memberWork r n i:ℝ) ≤ (((r+1)*n*156 : ℕ):ℝ) * tick i by
    exact_mod_cast h).trans (mul_le_mul_of_nonneg_left ht (by positivity))

theorem ready_of_accurate (hQ : Q.Valid) (T : I → LabelTask V r)
    (ht : ∀ i, Q.Supported (T i)) (n : ℕ) (e : Q.Reports I r)
    (he : ∀ s, |e s - Q.labelIdeal T s| ≤ 1/512) : Q.LabelsReady T n e := by
  intro i
  let q := T i
  obtain ⟨k,o,hk,hl,hu,ho,_⟩ := member_accurate hQ.acyclic (ht i).1
    (Q.one G Q.root) (Q.one q.F q.pin) (ht i).2 Q.weight Q.H q.label q.target Q.K n
    (by exact_mod_cast Q.H_pos) Q.weight_nonneg (Q.volume_ge hQ)
    (Q.one_valid hQ G le_rfl _) (net_ok G) (Q.one_valid hQ _ (ht i).1 _) (net_ok _)
    hQ.diameter hQ.cap (fun j => e (i,j)) (fun j => he (i,j))
  have hk' : Q.response e i = some (k,o) := hk
  have hr : Q.result e i = o := by rw [result,hk']; rfl
  obtain ⟨hm,hM⟩ := Q.upper_spec Reachable.rfl k hl hu
  exact ⟨k,by rw [hr,hk'],hm,hM,by rw [hr]; exact ho,Q.member_budget n k hu r⟩

variable [Fintype I]

def labelLaw (T : I → LabelTask V r) := Confidence.batch (Q.labelMean T) (Q.label_range T)

instance label_probability (T : I → LabelTask V r) : IsProbabilityMeasure (Q.labelLaw T) := by
  unfold labelLaw
  infer_instance

def labelTrials (I : Type) [Fintype I] (r : ℕ) (δ : ℝ) :=
  trialsFor (Fintype.card (Q.LabelSlot I r)) δ

/-- One finite family of possible requests, coupled before the choices
of threshold, pin and target. The budget is per queried task. -/
theorem labels [Nonempty I] (hQ : Q.Valid) (T : I → LabelTask V r)
    (ht : ∀ i, Q.Supported (T i)) (δ : ℝ) (hδ : 0 < δ) :
    let n := Q.labelTrials I r δ
    (Q.labelLaw T).real {ω | ¬ Q.LabelsReady T n (Confidence.estimate n ω)} ≤ δ := by
  have hcard : 0 < Fintype.card (Q.LabelSlot I r) := Fintype.card_pos
  obtain ⟨η,hn,hη,hlog,hb⟩ := fit_budget _ 1 hcard (by decide) δ hδ
  apply le_trans _ (le_trans (le_add_of_nonneg_right (by positivity)) hb)
  apply Confidence.batch_spec (Q.labelMean T) (Q.labelIdeal T) (Q.label_range T)
    (1/1024) (1/1024) η _ hn (by norm_num) hη (Q.label_bias T)
  · exact hlog.trans (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  intro e he
  exact Q.ready_of_accurate hQ T ht _ e (fun s => (he s).trans (by norm_num))

end Search
end PathPrinting.Forest
