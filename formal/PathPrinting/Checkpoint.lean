module

public import PathPrinting.Entries

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Finset Hash Recovery
variable {V I : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {σ : Q.Seeds} {r L : ℕ}

def loadBound (Q : CutPlan G) (W : ℕ) :=
  (1 + (Q.m+1) * (2 + Nat.log 2 (Nat.log 2 W))) * (1 + Q.L*Q.N^16)

namespace Entries

/-- Accounting data on processed entries. A final piece with no exit
or an exit lost from the preceding checkpoint requires no tag search.
For retained exits the actual failed search and its replies are required.
`p` is the nearest strict checkpoint, not the recursion parent. -/
structure Account (E : Q.Entries σ I) (c : V → ℕ) (p : I → Option I)
    (f : V ↪ Bits r) (τ : Fin L → Seed r) where
  par : I → Option I
  coded : I → Bool
  exit : I → V × V
  links : E.Links par p coded
  valid : Q.Valid
  root : Q.rootOK σ
  positive : ∀ z, 1 ≤ c z
  tagged : Q.Tagged σ f c τ
  skip : ∀ i v, p i = some v → coded i = false →
    ExitPair G (E.net i) (E.pin i) Q.target (exit i) ∧
      Omitted f c τ (E.net v) (E.net i) (E.pin i) (exit i)

variable {E : Q.Entries σ I} {c : V → ℕ} {p : I → Option I}
  {f : V ↪ Bits r} {τ : Fin L → Seed r} [Fintype I] [DecidableEq I]
  (A : E.Account c p f τ)

include A in
lemma Account.skips (v : I) (k : Fin (Q.m+1)) :
    ((skipped p (fun i => A.coded i = true) v).filter fun i => E.level i = k).card ≤
      2 + Nat.log 2 (Nat.log 2 (∑ z, c z)) := by
  let S := (skipped p (fun i => A.coded i = true) v).filter fun i => E.level i = k
  have info : ∀ i ∈ S, E.Below i v ∧ E.level i = k ∧
      ExitPair G (E.net i) (E.pin i) Q.target (A.exit i) ∧
      Omitted f c τ (E.net v) (E.net i) (E.pin i) (A.exit i) := by
    intro i hi
    simp only [S, skipped, mem_filter, mem_univ, true_and] at hi
    exact ⟨(A.links.ancestor hi.1.1).1,hi.2,A.skip i v hi.1.1 (Bool.eq_false_iff.mpr hi.1.2)⟩
  have hw (i : I) (hi : i ∈ S) :
      (region f c (E.net v) (E.pin i) (A.exit i).1 (A.exit i).2).Works τ := by
    unfold net
    rw [Q.graph_eq σ _ (info i hi).1.2]
    exact A.tagged _ (Nat.le_of_lt_succ (E.level v).isLt) _ _ _
  have hs := skipped_family f c τ A.valid.forest (show E.net v ≤ G from G.deleteEdges_le _)
    Q.route A.valid.path A.positive (E.pin v) S E.pin E.net A.exit
    (fun i hi => nested (info i hi).1) (fun i hi => (info i hi).1.2) (fun i _ => E.route i)
    (fun i hi j hj => E.distinct i j ((info i hi).2.1.trans (info j hj).2.1.symm))
    (fun i hi => (info i hi).2.2.1) hw (fun i hi => (info i hi).2.2.2)
  exact hs.trans (Nat.add_le_add_left (Nat.log_mono_right
    (Nat.log_mono_right (E.mass_le c v))) 2)

include A in
theorem Account.fiber (v : I) :
    (univ.filter fun i => p i = some v).card ≤ Q.loadBound (∑ z, c z) := by
  have h := skipped_total p (fun i => A.coded i = true) E.level _ A.skips
  rw [Fintype.card_fin] at h
  exact fiber_bound p A.par (fun i => A.coded i = true) _ _ h
    (A.links.fan A.valid A.root) A.links.inheritPtr.cover v

def counter (E : Q.Entries σ I) := ∑ i, Q.H (E.level i)

def base (E : Q.Entries σ I) (c : V → ℕ) (i : I) :=
  Real.sqrt ((Q.H (E.level i) : ℝ) * E.mass c i)

def Local (E : Q.Entries σ I) (c : V → ℕ) (p : I → Option I) (work : I → ℝ)
    (P : ℝ) : Prop :=
  ∀ i, work i ≤ P * (E.base c i + charge p (E.base c) i + charge p (charge p (E.base c)) i)

include A in
/-- The checkpoint multiplicity argument before imposing a counter
budget. Only the local cost inequality remains as a cost premise. -/
theorem Account.total (work : I → ℝ) (P : ℝ) (hP : 0 ≤ P) (hw : E.Local c p work P) :
    let B : ℝ := Q.loadBound (∑ z, c z)
    ∑ i, work i ≤ (1+B+B^2)*P * ∑ i, E.base c i := by
  exact sum_work_le p _ work _ P (fun _ => Real.sqrt_nonneg _) (Nat.cast_nonneg _) hP
    (fun v => Nat.cast_le.mpr (A.fiber v)) hw

include A in
/-- A prefix whose processed entries fit the counter budget. The node
that would exceed the budget is not processed or included in `E`. -/
theorem Account.rehearsal (work : I → ℝ) (P : ℝ) (hP : 0 ≤ P) (hw : E.Local c p work P)
    (budget : ℕ) (hbudget : E.counter ≤ budget) :
    let W := ∑ z, c z
    let B : ℝ := Q.loadBound W
    ∑ i, work i ≤ (1+B+B^2)*P * Real.sqrt budget *
      Real.sqrt (((Q.m+1:ℕ):ℝ) * W) := by
  have h := rehearsal_bound p E.level (fun i => (Q.H (E.level i) : ℝ))
    (fun i => (E.mass c i : ℝ)) work budget (∑ z, c z : ℕ) (Q.loadBound (∑ z, c z)) P
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
    (by rw [← Nat.cast_sum]; exact Nat.cast_le.mpr hbudget)
    (fun k => by rw [← Nat.cast_sum]; exact Nat.cast_le.mpr (E.level_mass c k))
    (Nat.cast_nonneg _) hP (fun v => Nat.cast_le.mpr (A.fiber v)) hw
  rw [Fintype.card_fin] at h
  exact h

end Entries
end PathPrinting.Forest.CutPlan
