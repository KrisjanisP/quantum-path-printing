module

public import PathPrinting.Cuts

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash

variable {V : Type} {G : SimpleGraph V} (Q : CutPlan G)

def cutLabels (σ : Q.Seeds) (i : ℕ) {x y : V} (p : G.Walk x y)
    (D : Finset (Fin Q.L)) : Finset (Bits Q.r) := by
  classical
  exact (Q.segment p).filter (fun z => ∃ j ∉ Q.disable σ i p D,
    Hash.hash (σ j) z ∈ Q.bucket (i+1))

theorem cutLabels_card (σ : Q.Seeds) (i : ℕ) {x y : V} (p : G.Walk x y)
    (D : Finset (Fin Q.L)) : (Q.cutLabels σ i p D).card ≤ Q.L * Q.N^16 := by
  classical
  let F : Fin Q.L → Finset (Bits Q.r) := fun j =>
    if j ∈ Q.disable σ i p D then ∅
    else (Q.segment p).filter (fun z => Hash.hash (σ j) z ∈ Q.bucket (i+1))
  have hsub : Q.cutLabels σ i p D ⊆ Finset.univ.biUnion F := by
    intro z hz
    simp only [cutLabels, Finset.mem_filter] at hz
    obtain ⟨j, hj, hzj⟩ := hz.2
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp [F, hj, hz.1, hzj]⟩
  calc
    _ ≤ (Finset.univ.biUnion F).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin Q.L)).card * Q.N^16 := by
      apply Finset.card_biUnion_le_card_mul
      intro j hj
      by_cases h : j ∈ Q.disable σ i p D
      · simp [F, h]
      · have hb : hits (Q.segment p) (Q.bucket (i+1)) (σ j) ≤ (Q.N : ℝ)^16 := by
          by_contra hn
          apply h
          simp [disable, lt_of_not_ge hn]
        have hc : ((Q.segment p).filter
            (fun z => Hash.hash (σ j) z ∈ Q.bucket (i+1))).card ≤ Q.N^16 := by
          unfold hits at hb
          exact_mod_cast hb
        simpa [F, h] using hc
    _ = Q.L * Q.N^16 := by simp

theorem mem_cutLabels (σ : Q.Seeds) (i : ℕ) {x y : V} (p : G.Walk x y)
    (D : Finset (Fin Q.L)) (e : Sym2 V) (he : e ∈ p.edges) :
    Q.label e ∈ Q.cutLabels σ i p D ↔
      e ∈ Q.cuts σ (i+1) (Q.disable σ i p D) := by
  classical
  simp [cutLabels, segment, labels, cuts, hit, he]

end PathPrinting.Forest.CutPlan
