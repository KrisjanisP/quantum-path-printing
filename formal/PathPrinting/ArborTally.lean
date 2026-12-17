module

public import PathPrinting.ArborBatch
public import PathPrinting.ScanPool

@[expose] public section
noncomputable section
open scoped Classical

namespace PathPrinting.Dialogue

variable {Ω X A : Type} {q : Menu Ω} {F : ∀ i, Finset (q.Answer i)}

/-- Every terminal label lies in `S`, even off the paths of selected replies. -/
def LeavesIn (S : Finset X) : Dialogue q X → Prop
  | .stop x => x ∈ S
  | .ask _ next => ∀ a, LeavesIn S (next a)

theorem leavesIn_bind {S : Finset A} (t : Dialogue q X) {k : X → Dialogue q A}
    (hk : ∀ x, LeavesIn S (k x)) : LeavesIn S (t.bind k) := by
  induction t with
  | stop x => exact hk x
  | ask i next ih => exact ih

/-- A bound on the number of residuals contributed by `t` when the
continuations at labels in `S` are already covered by a common pool. -/
def Cover (F : ∀ i, Finset (q.Answer i)) (S : Finset X) (t : Dialogue q X)
    (N : ℕ) : Prop :=
  ∀ {A : Type} (k : X → Dialogue q A),
    ∃ U : Finset (Dialogue q A), U.card ≤ N ∧
      ∀ W, (∀ x ∈ S, FitsPool F W (k x)) → FitsPool F (U ∪ W) (t.bind k)

theorem FitsPool.bind_of_leaves {S : Finset X} {t : Dialogue q X}
    {V : Finset (Dialogue q X)} {W : Finset (Dialogue q A)} {k : X → Dialogue q A}
    (h : FitsPool F V t) (hs : LeavesIn S t) (hk : ∀ x ∈ S, FitsPool F W (k x)) :
    FitsPool F (V.image (fun u => u.bind k) ∪ W) (t.bind k) := by
  induction t with
  | stop x => exact (hk x hs).mono Finset.subset_union_right
  | ask i next ih =>
    refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, h.1, rfl⟩), ?_⟩
    exact fun a ha => ih a (h.2 a ha) (hs a)

theorem FitsSize.cover {S : Finset X} {t : Dialogue q X} {N : ℕ}
    (h : FitsSize F t N) (hs : LeavesIn S t) : Cover F S t N := by
  intro A k
  obtain ⟨V, hV, ht⟩ := h
  exact ⟨V.image (fun u => u.bind k), Finset.card_image_le.trans hV,
    fun _ hk => ht.bind_of_leaves hs hk⟩

/-- Possible normalized tally labels, including zero for an empty ballot. -/
def ballotOutputs (n : ℕ) : Finset ℝ :=
  (Finset.range (n+1)).image (fun j : ℕ => (j:ℝ) / n)

theorem ballot_leaves (t : Dialogue q Bool) (n : ℕ) :
    LeavesIn (ballotOutputs n) (t.ballot n) := by
  have go (k : ℕ) (a : Fin (n+1)) (h : a.val+k ≤ n) :
      LeavesIn (ballotOutputs n) (ballot.go t n k a h) := by
    induction k generalizing a with
    | zero =>
      change (a.val:ℝ) / n ∈ ballotOutputs n
      exact Finset.mem_image.mpr ⟨a.val, Finset.mem_range.mpr a.isLt, rfl⟩
    | succ k ih =>
      rw [ballot.go]
      exact leavesIn_bind t (fun _ => ih _ _)
  exact go n 0 (by simp)

/-- A zero-round state contributes a terminal; a positive-round state
contributes a copy of the input pool bound to its two successor states. -/
private def ballotPoolAt (t : Dialogue q Bool) (n : ℕ) (V : Finset (Dialogue q Bool))
    (a : Fin (n+1)) : ℕ → Finset (Dialogue q ℝ)
  | 0 => {.stop ((a.val:ℝ) / n)}
  | k+1 =>
    if h : a.val+(k+1) ≤ n then
      V.image (fun u => u.bind fun b => ballot.go t n k (Recipe.bump a h b)
        (Recipe.bump_room a h b))
    else ∅

theorem ballot_size {t : Dialogue q Bool} {L : ℕ} (ht : FitsSize F t L) (n : ℕ) :
    FitsSize F (t.ballot n) ((n+1)*(n+1)*(L+1)) := by
  obtain ⟨V, hV, ht⟩ := ht
  let part : Fin (n+1) × Fin (n+1) → Finset (Dialogue q ℝ) :=
    fun z => ballotPoolAt t n V z.2 z.1.val
  let W := Finset.univ.biUnion part
  have sub (k : ℕ) (a : Fin (n+1)) (hk : k ≤ n) : ballotPoolAt t n V a k ⊆ W := by
    intro u hu
    exact Finset.mem_biUnion.mpr ⟨(⟨k, Nat.lt_succ_of_le hk⟩, a), Finset.mem_univ _, hu⟩
  have go (k : ℕ) (a : Fin (n+1)) (h : a.val+k ≤ n) :
      FitsPool F W (ballot.go t n k a h) := by
    induction k generalizing a with
    | zero =>
      change Dialogue.stop ((a.val:ℝ) / n) ∈ W
      exact sub 0 a (Nat.zero_le n) (by simp [ballotPoolAt])
    | succ k ih =>
      rw [ballot.go]
      let next : Bool → Dialogue q ℝ :=
        fun b => ballot.go t n k (Recipe.bump a h b) (Recipe.bump_room a h b)
      have hsub : V.image (fun u => u.bind next) ⊆ W := by
        simpa only [ballotPoolAt, dite_eq_left h, next] using sub (k+1) a (by omega)
      exact (ht.bind (k := next) (fun _ => ih _ _)).mono
        (Finset.union_subset hsub (fun _ hu => hu))
  have card_at (k : ℕ) (a : Fin (n+1)) : (ballotPoolAt t n V a k).card ≤ L+1 := by
    cases k with
    | zero => simp [ballotPoolAt]
    | succ k =>
      rw [ballotPoolAt]
      split
      · exact Finset.card_image_le.trans (hV.trans (Nat.le_succ _))
      · simp
  refine ⟨W, ?_, go n 0 (by simp)⟩
  simpa [W] using Finset.card_biUnion_le_card_mul Finset.univ part (L+1)
    (fun z _ => card_at z.1.val z.2)

theorem ballot_cover {t : Dialogue q Bool} {L : ℕ} (ht : FitsSize F t L) (n : ℕ) :
    Cover F (ballotOutputs n) (t.ballot n) ((n+1)*(n+1)*(L+1)) :=
  (ballot_size ht n).cover (ballot_leaves t n)

end PathPrinting.Dialogue
