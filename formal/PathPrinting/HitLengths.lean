module

public import PathPrinting.Branch
public import PathPrinting.Bisect

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash

variable {V : Type} {G : SimpleGraph V} (Q : CutPlan G) {x y : V}

theorem filter_card (p : G.Walk x y) (hp : p.IsPath) (B : Bits Q.r → Prop)
    [DecidablePred B] (P : Sym2 V → Bool)
    (hP : ∀ e, P e = true ↔ B (Q.label e)) :
    ((Q.segment p).filter B).card = (p.edges.filter P).length := by
  classical
  have heq : (Q.segment p).filter B = (p.edges.filter P).toFinset.map Q.label := by
    ext z
    simp only [segment, labels, Finset.mem_filter, Finset.mem_map, List.mem_toFinset,
      List.mem_filter]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hb⟩
      exact ⟨e, ⟨he, (hP e).mpr hb⟩, rfl⟩
    · rintro ⟨e, ⟨he, heP⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, (hP e).mp heP⟩
  rw [heq, Finset.card_map, List.toFinset_card_of_nodup (hp.isTrail.edges_nodup.filter _)]

def singleHit (σ : Q.Seeds) (i : ℕ) (j : Fin Q.L) (e : Sym2 V) : Bool := by
  classical
  exact decide (Q.hit σ i j e)

def combinedHit (σ : Q.Seeds) (i : ℕ) (D : Finset (Fin Q.L)) (e : Sym2 V) : Bool := by
  classical
  exact decide (e ∈ Q.cuts σ i D)

theorem hits_length (σ : Q.Seeds) (i : ℕ) (j : Fin Q.L) (p : G.Walk x y)
    (hp : p.IsPath) : hits (Q.segment p) (Q.bucket i) (σ j) =
      ((p.edges.filter (Q.singleHit σ i j)).length : ℝ) := by
  classical
  unfold hits
  congr 1
  apply Q.filter_card p hp
  intro e
  change (decide (Q.hit σ i j e) = true) ↔ Hash.hash (σ j) (Q.label e) ∈ Q.bucket i
  exact ⟨@of_decide_eq_true _ (Classical.propDecidable _),
    @decide_eq_true _ (Classical.propDecidable _)⟩

theorem cuts_length (σ : Q.Seeds) (i : ℕ) (D : Finset (Fin Q.L))
    (p : G.Walk x y) (hp : p.IsPath) :
    (Q.cutLabels σ i p D).card =
      (p.edges.filter (Q.combinedHit σ (i+1) (Q.disable σ i p D))).length := by
  classical
  unfold cutLabels
  apply Q.filter_card p hp
  intro e
  change (decide (e ∈ Q.cuts σ (i+1) (Q.disable σ i p D)) = true) ↔
    ∃ j ∉ Q.disable σ i p D, Hash.hash (σ j) (Q.label e) ∈ Q.bucket (i+1)
  exact ⟨@of_decide_eq_true _ (Classical.propDecidable _),
    @decide_eq_true _ (Classical.propDecidable _)⟩

end PathPrinting.Forest.CutPlan
