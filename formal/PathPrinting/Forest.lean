module

public import PathPrinting.Fiber
public import PathPrinting.Skip
public import PathPrinting.Payload

@[expose] public section

open Finset

namespace PathPrinting.Recovery

/-- Weighted volume of a finite vertex set. -/
def volume {α : Type*} (cap : α → ℕ) (s : Finset α) : ℕ := ∑ x ∈ s, cap x

/-- An entered prefix. Search failure and the candidate hypothesis are required
only for uncoded nodes with a strict checkpoint; no work bound is assumed here. -/
structure Prefix (ι κ α : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [DecidableEq α] where
  ambient : Finset α
  cap : α → ℕ
  D : ι → Finset α
  F : ι → Finset α
  level : ι → κ
  par : ι → Option ι
  p : ι → Option ι
  coded : ι → Bool
  fanout : ℕ
  U : ι → ℕ
  d : ι → ℕ
  searched : ι → ℕ → Prop
  positive : ∀ x ∈ ambient, 0 < cap x
  nonempty : ∀ i, (D i).Nonempty
  contained : ∀ i, D i ⊆ ambient
  separate : ∀ i j, level i = level j → i ≠ j → Disjoint (D i) (D j)
  ancestor : ∀ i v, p i = some v → D i ⊆ D v
  comparable : ∀ i j v, coded i = false → coded j = false →
    p i = some v → p j = some v → level i = level j → i ≠ j →
    D i ⊆ F j ∨ D j ⊆ F i
  cover : ∀ i v, p i = some v → par i = some v ∨
    ∃ u ∈ skipped p (fun i => coded i = true) v, par i = some u
  fan : ∀ u, (univ.filter fun i => par i = some u).card ≤ fanout
  estimateU : ∀ i v, coded i = false → p i = some v →
    volume cap (D v) ≤ U i ∧ U i ≤ 1024 * volume cap (D v)
  estimated : ∀ i v, coded i = false → p i = some v →
    volume cap (D i) ≤ d i ∧ d i ≤ 1024 * volume cap (D i)
  candidate : ∀ i v, coded i = false → p i = some v → 0 < volume cap (F i) →
    ∃ k, searched i k ∧ k * volume cap (F i) < 16 * U i
  failure : ∀ i v, coded i = false → p i = some v → ∀ k, searched i k →
    ¬ k * (d i)^2 ≤ 16 * 1024^2 * (U i)^2

lemma level_volume {ι κ α : Type*} [Fintype ι] [DecidableEq κ] [DecidableEq α]
    (ambient : Finset α) (cap : α → ℕ) (D : ι → Finset α) (level : ι → κ)
    (contained : ∀ i, D i ⊆ ambient)
    (separate : ∀ i j, level i = level j → i ≠ j → Disjoint (D i) (D j))
    (k : κ) : ∑ i ∈ univ.filter (fun i => level i = k), volume cap (D i) ≤
      volume cap ambient := by
  let s := univ.filter (fun i => level i = k)
  have hd : (s : Set ι).PairwiseDisjoint D := by
    intro i hi j hj hij
    exact separate i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) hij
  have hu : s.biUnion D ⊆ ambient := by
    intro x hx
    obtain ⟨i, _, hx⟩ := mem_biUnion.mp hx
    exact contained i hx
  calc
    ∑ i ∈ s, volume cap (D i) = ∑ x ∈ s.biUnion D, cap x := by
      simp only [volume]
      rw [sum_biUnion hd]
    _ ≤ volume cap ambient := sum_le_sum_of_subset hu

namespace Prefix

variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [DecidableEq α] (t : Prefix ι κ α)

def mass (i : ι) : ℕ := volume t.cap (t.D i)
def W : ℕ := volume t.cap t.ambient
def B : ℕ := (1 + Fintype.card κ * (2 + Nat.log 2 (Nat.log 2 t.W))) * t.fanout

lemma mass_pos (i : ι) : 0 < t.mass i := by
  exact sum_pos (fun x hx => t.positive x (t.contained i hx)) (t.nonempty i)

lemma skip (i v : ι) (hc : t.coded i = false) (hp : t.p i = some v) :
    volume t.cap (t.F i) * t.mass v < (t.mass i)^2 := by
  exact PathPrinting.bucket_skip _ _ _ _ _ _ (t.mass_pos i)
    (t.estimateU i v hc hp).1 (t.estimateU i v hc hp).2
    (t.estimated i v hc hp).1 (t.estimated i v hc hp).2
    (t.candidate i v hc hp) (t.failure i v hc hp)

lemma skipped_level (v : ι) (k : κ) :
    ((skipped t.p (fun i => t.coded i = true) v).filter fun i => t.level i = k).card ≤
      2 + Nat.log 2 (Nat.log 2 t.W) := by
  let s := (skipped t.p (fun i => t.coded i = true) v).filter fun i => t.level i = k
  have info : ∀ i ∈ s, t.p i = some v ∧ t.coded i = false ∧ t.level i = k := by
    intro i hi
    simp only [s, mem_filter, skipped, mem_univ, true_and] at hi
    exact ⟨hi.1.1, Bool.eq_false_iff.mpr hi.1.2, hi.2⟩
  have hs := PathPrinting.skip_finset s (t.D v) t.D t.F t.cap
    (fun x hx => t.positive x (t.contained v hx))
    (fun i _ => t.nonempty i)
    (fun i hi => t.ancestor i v (info i hi).1)
    (fun i hi j hj hne => t.separate i j ((info i hi).2.2.trans (info j hj).2.2.symm) hne)
    (fun i hi => t.skip i v (info i hi).2.1 (info i hi).1)
    (fun i hi j hj hne => t.comparable i j v (info i hi).2.1 (info j hj).2.1
      (info i hi).1 (info j hj).1 ((info i hi).2.2.trans (info j hj).2.2.symm) hne)
  have hv : t.mass v ≤ t.W := sum_le_sum_of_subset (t.contained v)
  exact hs.trans (Nat.add_le_add_left (Nat.log_mono_right (Nat.log_mono_right hv)) 2)

lemma fiber (v : ι) : (univ.filter fun i => t.p i = some v).card ≤ t.B := by
  apply fiber_bound t.p t.par (fun i => t.coded i = true)
    (Fintype.card κ * (2 + Nat.log 2 (Nat.log 2 t.W))) t.fanout
    (skipped_total t.p (fun i => t.coded i = true) t.level _ t.skipped_level)
    t.fan t.cover v

lemma level_mass (k : κ) : ∑ i ∈ univ.filter (fun i => t.level i = k), t.mass i ≤ t.W := by
  exact level_volume t.ambient t.cap t.D t.level t.contained t.separate k

/-- Rehearsal work, with local charges at up to two strict checkpoints. -/
lemma rehearsal (H work : ι → ℝ) (A P : ℝ)
    (hH : ∀ i, 0 ≤ H i) (hP : 0 ≤ P) (hA : ∑ i, H i ≤ A)
    (hw : ∀ i, work i ≤ P * (Real.sqrt (H i * (t.mass i : ℝ)) +
      charge t.p (fun i => Real.sqrt (H i * (t.mass i : ℝ))) i +
      charge t.p (charge t.p (fun i => Real.sqrt (H i * (t.mass i : ℝ)))) i)) :
    ∑ i, work i ≤ (1 + (t.B : ℝ) + (t.B : ℝ)^2) * P * Real.sqrt A *
      Real.sqrt ((Fintype.card κ : ℝ) * (t.W : ℝ)) := by
  apply rehearsal_bound t.p t.level H (fun i => (t.mass i : ℝ)) work A t.W t.B P
    hH (fun _ => Nat.cast_nonneg _) hA ?_ (Nat.cast_nonneg _) hP ?_ hw
  · intro k
    exact_mod_cast t.level_mass k
  · intro v
    exact_mod_cast t.fiber v

end Prefix
end PathPrinting.Recovery
