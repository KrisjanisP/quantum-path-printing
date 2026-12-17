module

public import PathPrinting.RankScan

@[expose] public section
noncomputable section
open scoped Classical

namespace PathPrinting.Dialogue

variable {Ω A : Type} {q : Menu Ω}

theorem FitsSize.two {F : ∀ i, Finset (q.Answer i)} {i : q.Index}
    {k : q.Answer i → Dialogue q A} {t u : Dialogue q A} {M N : ℕ}
    (ht : FitsSize F t M) (hu : FitsSize F u N) (hk : ∀ v, k v = t ∨ k v = u) :
    FitsSize F (.ask i k) (1 + M + N) := by
  obtain ⟨U, hU, ht⟩ := ht
  obtain ⟨V, hV, hu⟩ := hu
  refine ⟨insert (.ask i k) (U ∪ V), ?_, ?_⟩
  · have hc := Finset.card_insert_le (.ask i k) (U ∪ V)
    have hd := Finset.card_union_le U V
    omega
  · refine ⟨Finset.mem_insert_self _ _, fun v _ => ?_⟩
    rcases hk v with hv | hv
    · rw [hv]
      exact ht.mono (fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
    · rw [hv]
      exact hu.mono (fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))

end PathPrinting.Dialogue

namespace PathPrinting.Forest.Search

open Dialogue
variable {V I : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)
  (r n : ℕ) (a : I) (i : Q.Clock)
  (F : ∀ t, Finset ((Q.labelMenu I r n).Answer t))

omit [Fintype V] in
theorem rankDown_size (d lo : ℕ) :
    FitsSize F (Q.rankDown r n a i d lo) (2*2^d - 1) := by
  classical
  induction d generalizing lo with
  | zero =>
    simpa [rankDown] using
      FitsSize.stop F (if h : lo < 2^r then some ⟨lo,h⟩ else none : RankReply r)
  | succ d ih =>
    by_cases h : lo + 2^d < 2^r
    · rw [rankDown, dite_eq_left h]
      apply FitsSize.mono (FitsSize.two (ih lo) (ih (lo+2^d)) (by
        intro v
        split <;> simp))
      have hp : 0 < 2^d := by positivity
      rw [pow_succ]
      omega
    · rw [rankDown, dite_eq_right h]
      apply FitsSize.mono (FitsSize.stop F (none : RankReply r))
      have hp : 0 < 2^d := by positivity
      rw [pow_succ]
      omega

omit [Fintype V] in
theorem rankScan_size :
    FitsSize F (Q.rankScan r n a i) (2*2^r+1) := by
  classical
  unfold rankScan
  apply FitsSize.mono (FitsSize.two (Q.rankDown_size r n a i F r 0)
    (FitsSize.stop F (none : RankReply r)) (by
      intro v
      split <;> simp))
  have hp : 0 < 2^r := by positivity
  omega

end PathPrinting.Forest.Search
