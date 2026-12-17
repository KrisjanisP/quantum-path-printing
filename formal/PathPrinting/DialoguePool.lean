module

public import PathPrinting.SingleUse

@[expose] public section
noncomputable section
open scoped Classical

namespace PathPrinting.Dialogue

variable {Ω A B : Type} {q : Menu Ω}

/-- The pool contains the residual trees reachable using the selected answers. -/
def FitsPool (F : ∀ i, Finset (q.Answer i)) (U : Finset (Dialogue q A)) :
    Dialogue q A → Prop
  | .stop a => .stop a ∈ U
  | .ask i k => .ask i k ∈ U ∧ ∀ b ∈ F i, FitsPool F U (k b)

theorem FitsPool.mono {F : ∀ i, Finset (q.Answer i)} {U V : Finset (Dialogue q A)}
    {t : Dialogue q A} (h : FitsPool F U t) (hUV : U ⊆ V) : FitsPool F V t := by
  induction t with
  | stop a => exact hUV h
  | ask i k ih => exact ⟨hUV h.1, fun b hb => ih b (h.2 b hb)⟩

theorem FitsPool.bind {F : ∀ i, Finset (q.Answer i)}
    {U : Finset (Dialogue q A)} {W : Finset (Dialogue q B)}
    {t : Dialogue q A} {k : A → Dialogue q B}
    (h : FitsPool F U t) (hk : ∀ a, FitsPool F W (k a)) :
    FitsPool F (U.image (fun z => z.bind k) ∪ W) (t.bind k) := by
  induction t with
  | stop a => exact (hk a).mono Finset.subset_union_right
  | ask i next ih =>
    refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, h.1, rfl⟩), ?_⟩
    exact fun b hb => ih b (h.2 b hb)

/-- A bound on the number of distinct reachable residual trees. -/
def FitsSize (F : ∀ i, Finset (q.Answer i)) (t : Dialogue q A) (N : ℕ) :=
  ∃ U, U.card ≤ N ∧ FitsPool F U t

theorem FitsSize.stop (F : ∀ i, Finset (q.Answer i)) (a : A) :
    FitsSize F (.stop a) 1 := by
  exact ⟨{.stop a}, by simp, by simp [FitsPool]⟩

theorem FitsSize.ask {F : ∀ i, Finset (q.Answer i)} {i : q.Index}
    {k : q.Answer i → Dialogue q A} {N : ℕ}
    (h : ∀ b ∈ F i, FitsSize F (k b) N) :
    FitsSize F (.ask i k) (1 + (F i).card * N) := by
  have hex : ∀ b, ∃ U : Finset (Dialogue q A),
      U.card ≤ N ∧ (b ∈ F i → FitsPool F U (k b)) := by
    intro b
    by_cases hb : b ∈ F i
    · obtain ⟨U, hc, hp⟩ := h b hb
      exact ⟨U, hc, fun _ => hp⟩
    · exact ⟨∅, by simp, fun h => (hb h).elim⟩
  choose U hc hp using hex
  refine ⟨insert (.ask i k) ((F i).biUnion U), ?_, ?_⟩
  · calc
      _ ≤ ((F i).biUnion U).card + 1 := Finset.card_insert_le _ _
      _ ≤ (F i).card * N + 1 := by
        apply Nat.add_le_add_right
        calc
          _ ≤ ∑ b ∈ F i, (U b).card := Finset.card_biUnion_le
          _ ≤ ∑ _b ∈ F i, N := Finset.sum_le_sum (fun b _ => hc b)
          _ = (F i).card * N := by simp
      _ = 1 + (F i).card * N := Nat.add_comm _ _
  · refine ⟨Finset.mem_insert_self _ _, fun b hb => (hp b hb).mono ?_⟩
    intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b, hb, hx⟩)

theorem FitsSize.bind {F : ∀ i, Finset (q.Answer i)}
    {t : Dialogue q A} {k : A → Dialogue q B} {M : ℕ}
    {W : Finset (Dialogue q B)} (h : FitsSize F t M)
    (hk : ∀ a, FitsPool F W (k a)) :
    FitsSize F (t.bind k) (M + W.card) := by
  obtain ⟨U, hc, hp⟩ := h
  refine ⟨U.image (fun z => z.bind k) ∪ W, ?_, hp.bind hk⟩
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans hc) _)

theorem pool_family {I : Type} [Fintype I] {F : ∀ i, Finset (q.Answer i)}
    {t : I → Dialogue q A} {N : ℕ} (h : ∀ i, FitsSize F (t i) N) :
    ∃ U, U.card ≤ Fintype.card I * N ∧ ∀ i, FitsPool F U (t i) := by
  choose U hc hp using h
  refine ⟨Finset.univ.biUnion U, ?_, ?_⟩
  · calc
      _ ≤ ∑ i ∈ Finset.univ, (U i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.univ, N := Finset.sum_le_sum (fun i _ => hc i)
      _ = Fintype.card I * N := by simp
  · intro i
    exact (hp i).mono (fun x hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)

end PathPrinting.Dialogue
