module

public import PathPrinting.Flow
public import PathPrinting.PathEnergy
public import PathPrinting.Existence

@[expose] public section

noncomputable section

namespace PathPrinting.GraphFlow

open scoped BigOperators
open SimpleGraph

variable {V : Type*} [Fintype V]

/-- A single enumeration for every graph-facing statement, independent of edge decidability. -/
noncomputable scoped instance edgeFintype (G : SimpleGraph V) : Fintype G.edgeSet :=
  Fintype.ofFinite _

/-- An orientation represents each unoriented graph edge by its endpoints. -/
def IsOrientation (G : SimpleGraph V) (N : Flow.Net V G.edgeSet) : Prop :=
  ∀ e, s(N.tail e, N.head e) = e.val

omit [Fintype V] in
theorem exists_orientation (G : SimpleGraph V) :
    ∃ N : Flow.Net V G.edgeSet, IsOrientation G N := by
  classical
  have h : ∀ e : G.edgeSet, ∃ a b : V, s(a,b) = e.val := by
    intro e
    induction e.val using Sym2.ind with
    | _ a b => exact ⟨a, b, rfl⟩
  choose a b hab using h
  exact ⟨⟨a, b⟩, hab⟩

theorem grad_energy (G : SimpleGraph V) (N : Flow.Net V G.edgeSet)
    (hN : IsOrientation G N) (p : V → ℝ) :
    Flow.energy (Flow.grad N p) = PathEnergy.energy G p := by
  classical
  calc
    Flow.energy (Flow.grad N p) = ∑ e : G.edgeSet, PathEnergy.dropSq p e.val := by
      apply Finset.sum_congr rfl
      intro e _
      simp only [Flow.grad, ← hN e, PathEnergy.dropSq_mk]
    _ = PathEnergy.energy G p := by
      unfold PathEnergy.energy
      symm
      convert Finset.sum_subtype (p := fun e : Sym2 V => e ∈ G.edgeSet)
        G.edgeFinset (fun _ => SimpleGraph.mem_edgeFinset) (PathEnergy.dropSq p) using 1
      congr 1
      ext e
      simp

/-- A trail carries a unit flow taking only the values zero and plus or minus one. -/
theorem exists_trail_flow (G : SimpleGraph V) (N : Flow.Net V G.edgeSet)
    (hN : IsOrientation G N) {x y : V} (w : G.Walk x y) (hw : w.IsTrail) :
    ∃ t : G.edgeSet → ℝ, Flow.UnitFlow N x y t ∧
      (∀ e, t e ≠ 0 ↔ e.val ∈ w.edges) ∧
      (∀ e, t e = 0 ∨ t e = 1 ∨ t e = -1) := by
  classical
  induction w with
  | nil =>
      refine ⟨0, ?_, ?_, ?_⟩
      · intro p
        simp [Flow.grad]
      · intro e
        simp
      · intro e
        simp
  | @cons u v z h w ih =>
      have ht := (Walk.isTrail_cons h w).mp hw
      obtain ⟨t, hunit, hsupp, hval⟩ := ih ht.1
      let e0 : G.edgeSet := ⟨s(u,v), h⟩
      have hzero : t e0 = 0 := by
        by_contra hn
        exact ht.2 ((hsupp e0).mp hn)
      have hor : (N.tail e0 = u ∧ N.head e0 = v) ∨
          (N.tail e0 = v ∧ N.head e0 = u) := by
        have he := hN e0
        change s(N.tail e0, N.head e0) = s(u,v) at he
        have he' := (Sym2.mk_eq_mk_iff
          (p := (N.tail e0, N.head e0)) (q := (u,v))).mp he
        rcases he' with he' | he'
        · exact Or.inl ⟨congrArg Prod.fst he', congrArg Prod.snd he'⟩
        · exact Or.inr ⟨congrArg Prod.fst he', congrArg Prod.snd he'⟩
      let c : ℝ := if N.tail e0 = u then 1 else -1
      have hc : c = 1 ∨ c = -1 := by
        dsimp [c]
        split_ifs <;> simp
      have hc0 : c ≠ 0 := by rcases hc with h | h <;> rw [h] <;> norm_num
      have hcgrad (p : V → ℝ) : c * Flow.grad N p e0 = p u - p v := by
        rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · simp [c, ha, hb, Flow.grad]
        · have hvu : v ≠ u := Ne.symm h.ne
          simp [c, ha, hb, hvu, Flow.grad]
      let q : G.edgeSet → ℝ := fun e => t e + if e = e0 then c else 0
      refine ⟨q, ?_, ?_, ?_⟩
      · intro p
        change ∑ e, (t e + if e = e0 then c else 0) * Flow.grad N p e = _
        simp only [add_mul, Finset.sum_add_distrib, hunit p]
        have : (∑ e : G.edgeSet, (if e = e0 then c else 0) * Flow.grad N p e) =
            c * Flow.grad N p e0 := by
          simp
        rw [this, hcgrad]
        ring
      · intro e
        by_cases he : e = e0
        · subst e
          simp [q, hzero, hc0, e0]
        · have hv : e.val ≠ s(u,v) := by
            intro hv
            apply he
            exact Subtype.ext hv
          simp [q, he, hsupp, Walk.edges_cons, hv]
      · intro e
        by_cases he : e = e0
        · subst e
          simp only [q, hzero, zero_add]
          exact hc.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))
        · simpa [q, he] using hval e

/-- A simple path gives a ternary unit flow of energy equal to its length. -/
theorem exists_path_flow (G : SimpleGraph V) (N : Flow.Net V G.edgeSet)
    (hN : IsOrientation G N) {x y : V} (w : G.Walk x y) (hw : w.IsPath) :
    ∃ t : G.edgeSet → ℝ, Flow.UnitFlow N x y t ∧
      Flow.energy t = (w.length : ℝ) ∧
      (∀ e, t e ≠ 0 ↔ e.val ∈ w.edges) ∧
      (∀ e, t e = 0 ∨ t e = 1 ∨ t e = -1) := by
  classical
  obtain ⟨t, hu, hs, hv⟩ := exists_trail_flow G N hN w hw.isTrail
  refine ⟨t, hu, ?_, hs, hv⟩
  have hcard : (Finset.univ.filter fun e : G.edgeSet => e.val ∈ w.edges).card =
      w.edges.toFinset.card := by
    apply Finset.card_bij (fun e _ => e.val)
    · intro e he
      simpa using (Finset.mem_filter.mp he).2
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro b hb
      have hb' : b ∈ w.edges := List.mem_toFinset.mp hb
      refine ⟨⟨b, w.edges_subset_edgeSet hb'⟩, ?_, rfl⟩
      simp [hb']
  calc
    Flow.energy t = ∑ e : G.edgeSet, if e.val ∈ w.edges then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : e.val ∈ w.edges
      · have hn := (hs e).mpr he
        rcases hv e with h | h | h
        · exact (hn h).elim
        · simp [he, h]
        · simp [he, h]
      · have hz : t e = 0 := by
          by_contra hn
          exact he ((hs e).mp hn)
        simp [he, hz]
    _ = ((Finset.univ.filter fun e : G.edgeSet => e.val ∈ w.edges).card : ℝ) := by
      exact Finset.sum_boole _ _
    _ = (w.length : ℝ) := by
      rw [hcard, List.toFinset_card_of_nodup hw.isTrail.edges_nodup, Walk.length_edges]

/-- The electric flow is no more energetic than a simple path. -/
theorem exists_electric_le_path (G : SimpleGraph V) (N : Flow.Net V G.edgeSet)
    (hN : IsOrientation G N) {x y : V} (w : G.Walk x y) (hw : w.IsPath) :
    ∃ f : G.edgeSet → ℝ, Flow.Electric N x y f ∧ Flow.energy f ≤ (w.length : ℝ) := by
  obtain ⟨t, ht, he, _, _⟩ := exists_path_flow G N hN w hw
  obtain ⟨f, hf⟩ := Flow.exists_electric ht
  refine ⟨f, hf, ?_⟩
  have hid := Flow.residual_identity hf ht
  have hn := Flow.energy_nonneg (fun e => t e - f e)
  linarith

end PathPrinting.GraphFlow
