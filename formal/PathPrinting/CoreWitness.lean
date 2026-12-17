module

public import PathPrinting.CoreDegree
public import PathPrinting.Wires

@[expose] public section

noncomputable section
namespace PathPrinting.Blocks
open SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {s t : V} {w : ℕ}

attribute [local instance] Classical.propDecidable

def kept (H : SimpleGraph V) (s t : V) : Set V :=
  {v | v = s ∨ v = t ∨ 3 ≤ H.degree v}

def mouths (H : SimpleGraph V) (K : Set V) : Set (V × V) :=
  {e | e.1 ∈ K ∧ H.Adj e.1 e.2}

/-- Each kept vertex contributes one ordered pair for each of its neighbors. -/
theorem mouths_card (H : SimpleGraph V) (K : Set V) :
    (mouths H K).ncard = ∑ x ∈ K.toFinset, H.degree x := by
  let e : (mouths H K : Set (V × V)) ≃ Σ x : K, H.neighborSet x.1 :=
    { toFun := fun p => ⟨⟨p.val.1,p.property.1⟩,⟨p.val.2,p.property.2⟩⟩
      invFun := fun p => ⟨(p.1.val,p.2.val),p.1.property,p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_sigma,
    Finset.sum_subtype _ (fun _ => Set.mem_toFinset) (fun x => H.degree x)]
  exact Fintype.sum_congr _ _ fun x => H.card_neighborSet_eq_degree x

private theorem kept_subset_route (hst : G.Reachable s t) :
    kept (core G s t) s t ⊆ {v | OnRoute G s t v} := by
  obtain ⟨p,hp⟩ := hst.exists_isPath
  intro v hv
  rcases hv with rfl | rfl | hd
  · exact ⟨p,hp,p.start_mem_support⟩
  · exact ⟨p,hp,p.end_mem_support⟩
  · by_contra hn
    rw [core_zero hn] at hd
    omega

private theorem core_rank_sum (hne : s ≠ t)
    (hw : RankLE (core G s t) {v | OnRoute G s t v} w) :
    (∑ x ∈ ({v | OnRoute G s t v} : Set V).toFinset, (core G s t).degree x) + 2 ≤
      2 * ({v | OnRoute G s t v} : Set V).ncard + 2 * w := by
  let H := core G s t
  let S : Set V := {v | OnRoute G s t v}
  have hi : inside H S = H.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [inside_mk, mem_edgeSet]
      exact ⟨And.left, fun he => ⟨he,he.2.1,he.2.2⟩⟩
  have hsupport : H.support = S := by
    ext x
    rw [mem_support]
    exact ⟨fun ⟨_,he⟩ => he.2.1,
      fun hx => (degree_pos_iff_exists_adj _ _).mp (core_pos hne hx)⟩
  have hfin : H.support.toFinset = S.toFinset := by
    ext x
    simp [hsupport]
  have hsum := H.sum_degrees_support_eq_twice_card_edges
  rw [hfin, edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hsum
  change (inside H S).ncard + 1 ≤ S.ncard + w at hw
  rw [hi] at hw
  change (∑ x ∈ S.toFinset, H.degree x) + 2 ≤ 2 * S.ncard + 2 * w
  omega

/-- The terminals and the vertices of degree at least three in a core of rank at most `w`. -/
theorem kept_count (hne : s ≠ t) (hst : G.Reachable s t)
    (hw : RankLE (core G s t) {v | OnRoute G s t v} w) :
    (kept (core G s t) s t).ncard ≤ 2*w+2 := by
  classical
  let H := core G s t
  let S : Set V := {v | OnRoute G s t v}
  let K := kept H s t
  have hK : S.toFinset.filter (fun x => x ∈ K) = K.toFinset := by
    ext x
    simp only [Finset.mem_filter, Set.mem_toFinset]
    exact and_iff_right_of_imp fun hx => kept_subset_route hst hx
  have hterm : (S.toFinset.filter (fun x => x = s ∨ x = t)).card ≤ 2 := by
    calc
      _ ≤ ({s,t} : Finset V).card := Finset.card_le_card (by
        intro x hx
        simpa only [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_filter.mp hx).2)
      _ = 2 := Finset.card_pair hne
  -- Pay for the unit above baseline at kept vertices, and allow a deficit of two at each terminal.
  have hpoint : ∀ x ∈ S.toFinset, 2 + (if x ∈ K then 1 else 0) ≤
      H.degree x + (if x = s ∨ x = t then 2 else 0) := by
    intro x hx
    have hv := Set.mem_toFinset.mp hx
    by_cases ht : x = s ∨ x = t
    · have hp := core_pos hne hv
      have hk : x ∈ K := ht.elim Or.inl (Or.inr ∘ Or.inl)
      simp only [ite_eq_left hk, ite_eq_left ht]
      change 1 ≤ H.degree x at hp
      omega
    · have hxs : x ≠ s := fun he => ht (Or.inl he)
      have hxt : x ≠ t := fun he => ht (Or.inr he)
      by_cases hk : x ∈ K
      · have hd : 3 ≤ H.degree x := by
          simpa [K, kept, hxs, hxt] using hk
        simpa [hk, ht] using hd
      · simpa [hk, ht] using core_two hv hxs hxt
  have hs := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hs
  rw [hK] at hs
  simp only [← Set.ncard_eq_toFinset_card', Nat.cast_id] at hs
  have hr : (∑ x ∈ S.toFinset, H.degree x) + 2 ≤ 2 * S.ncard + 2 * w :=
    core_rank_sum hne hw
  change K.ncard ≤ 2*w+2
  omega

/-- The number of ordered core edges leaving kept vertices is at most `6*w+2`. -/
theorem mouth_count (hne : s ≠ t) (hst : G.Reachable s t)
    (hw : RankLE (core G s t) {v | OnRoute G s t v} w) :
    (mouths (core G s t) (kept (core G s t) s t)).ncard ≤ 6*w+2 := by
  classical
  let H := core G s t
  let S : Set V := {v | OnRoute G s t v}
  let K := kept H s t
  have hKS : K.toFinset ⊆ S.toFinset := by
    intro x hx
    exact Set.mem_toFinset.mpr (kept_subset_route hst (Set.mem_toFinset.mp hx))
  have houtside : 2 * (S.toFinset \ K.toFinset).card ≤
      ∑ x ∈ S.toFinset \ K.toFinset, H.degree x := by
    rw [mul_comm, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro x hx
    obtain ⟨hxS,hxK⟩ := Finset.mem_sdiff.mp hx
    have hnK : x ∉ K := fun he => hxK (Set.mem_toFinset.mpr he)
    exact core_two (Set.mem_toFinset.mp hxS) (fun he => hnK (Or.inl he))
      (fun he => hnK (Or.inr (Or.inl he)))
  have hcard := Finset.card_sdiff_add_card_eq_card hKS
  simp only [← Set.ncard_eq_toFinset_card'] at hcard
  have hsum := Finset.sum_sdiff (f := fun x => H.degree x) hKS
  have hr : (∑ x ∈ S.toFinset, H.degree x) + 2 ≤ 2 * S.ncard + 2 * w :=
    core_rank_sum hne hw
  have hk : K.ncard ≤ 2*w+2 := kept_count hne hst hw
  change (mouths H K).ncard ≤ 6*w+2
  rw [mouths_card]
  omega

end PathPrinting.Blocks
