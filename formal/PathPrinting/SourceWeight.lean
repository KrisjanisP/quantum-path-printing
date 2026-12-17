module

public import PathPrinting.Checkpoint

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Entries

open SimpleGraph Finset Hash Recovery
variable {V I : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {σ : Q.Seeds} {r L : ℕ}

theorem source_mass [Fintype I] (E : Q.Entries σ I) (c : V → ℕ)
    (k : Fin (Q.m+1)) :
    ∑ i ∈ univ.filter (fun i => E.level i = k), E.mass c i ≤
      ∑ z ∈ zone G Q.source, c z := by
  classical
  apply level_volume (zone G Q.source) c E.vertices E.level
    ?_ E.distinct k
  intro i z hz
  apply (mem_zone _ _ _).mpr
  exact (Walk.reachable_of_mem_support Q.route.start_mem_support (E.route i)).trans
    (((mem_zone _ _ _).mp hz).mono (show E.net i ≤ G from G.deleteEdges_le _))

variable {E : Q.Entries σ I} {c : V → ℕ} {p : I → Option I}
  {f : V ↪ Bits r} {τ : Fin L → Seed r} [Fintype I] [DecidableEq I]
  (A : E.Account c p f τ)

include A in
theorem Account.source_rehearsal (work : I → ℝ) (P : ℝ) (hP : 0 ≤ P)
    (hw : E.Local c p work P) (budget : ℕ) (hbudget : E.counter ≤ budget) :
    let B : ℝ := Q.loadBound (∑ z, c z)
    ∑ i, work i ≤ (1+B+B^2)*P * Real.sqrt budget *
      Real.sqrt (((Q.m+1:ℕ):ℝ) * (∑ z ∈ zone G Q.source, c z)) := by
  have h := rehearsal_bound p E.level (fun i => (Q.H (E.level i) : ℝ))
    (fun i => (E.mass c i : ℝ)) work budget (∑ z ∈ zone G Q.source, c z : ℕ)
    (Q.loadBound (∑ z, c z)) P
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
    (by rw [← Nat.cast_sum]; exact Nat.cast_le.mpr hbudget)
    (fun k => by rw [← Nat.cast_sum]; exact Nat.cast_le.mpr (E.source_mass c k))
    (Nat.cast_nonneg _) hP (fun v => Nat.cast_le.mpr (A.fiber v)) hw
  rw [Fintype.card_fin] at h
  exact h

end PathPrinting.Forest.CutPlan.Entries
