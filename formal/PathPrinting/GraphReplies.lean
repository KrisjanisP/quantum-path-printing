module

public import PathPrinting.Regions

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open Hash SimpleGraph

variable {V : Type} [Fintype V] {r : ℕ}

def bucketAt (f : V ↪ Bits r) (c : V → ℕ) (s : Seed r)
    (j : Fin (r+1)) (y : V) : Fin (2^r) :=
  ⟨((ranks r) (Hash.hash s (f y))).val / (2^j.val * c y),
    (Nat.div_le_self _ _).trans_lt ((ranks r) (Hash.hash s (f y))).isLt⟩

variable (f : V ↪ Bits r) (c : V → ℕ) (K : SimpleGraph V) (x u v : V)
  (s : Seed r) (j : Fin (r+1))

lemma key_apply (y : V) :
    (region f c K x u v).key s j (f y) = bucketAt f c s j y := by
  apply Fin.ext
  simp [Direction.key, region, gridBucket, bucketAt]

def byRank (f : V ↪ Bits r) (y : V) := ranks r (f y)

structure GraphReplies (R : Direction.Replies) : Prop where
  first : LabelResult (bucketAt f c s j) (· ∈ far K x u v) R.first
  read : ∀ k < 2^r, LabelResult (byRank f)
    (fun y => (bucketAt f c s j y).val = k ∧ K.Reachable x y) (R.read k)
  exceptAt : ∀ k < 2^r, ∀ b < 2^r, LabelResult (byRank f)
    (fun y => ((bucketAt f c s j y).val = k ∧ (byRank f y).val ≠ b) ∧
      K.Reachable x y) (R.exceptAt k b)

theorem graph_matches (R : Direction.Replies) (h : GraphReplies f c K x u v s j R) :
    (region f c K x u v).Matches s j R := by
  classical
  constructor
  · have h' := (map_label f (far K x u v) (region f c K x u v |>.key s j)
      (fun _ => True) R.first).mp (by simpa [key_apply] using h.first)
    simpa [region] using h'
  · intro k hk
    have h' := (map_label f (zone K x) (ranks r)
      (fun z => ((region f c K x u v).key s j z).val = k) (R.read k)).mp
      (by simpa [LabelResult, byRank, key_apply, and_comm] using h.read k hk)
    exact h'
  · intro k hk b hb
    have hlocal := h.exceptAt k hk b hb
    change LabelResult (fun z => ranks r (f z))
      (fun z => ((bucketAt f c s j z).val = k ∧ ((ranks r) (f z)).val ≠ b) ∧
        K.Reachable x z) (R.exceptAt k b) at hlocal
    have h' := (map_label f (zone K x) (ranks r)
      (fun z => ((region f c K x u v).key s j z).val = k ∧
        ((ranks r) z).val ≠ b) (R.exceptAt k b)).mp
      (by simpa only [mem_zone, key_apply, and_comm, and_left_comm, and_assoc] using hlocal)
    simpa only [Direction.inBucket, region, and_assoc] using h'

theorem graph_read {y : V} (hy : K.Reachable x y) (k : ℕ) (out : Option ℕ)
    (h : LabelResult (byRank f)
      (fun z => (bucketAt f c s j z).val = k ∧ K.Reachable y z) out) :
    LabelResult (ranks r) ((region f c K x u v).inBucket s j k) out := by
  classical
  have hr (z : V) : K.Reachable y z ↔ K.Reachable x z :=
    ⟨fun hz => hy.trans hz, fun hz => hy.symm.trans hz⟩
  have h' := (map_label f (zone K x) (ranks r)
    (fun z => ((region f c K x u v).key s j z).val = k) out).mp
    (by simpa [LabelResult, byRank, key_apply, hr, and_comm] using h)
  exact h'

end PathPrinting.Forest
