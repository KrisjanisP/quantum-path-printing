module

public import PathPrinting.SearchRecipe
public import PathPrinting.Tally

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open SimpleGraph MeasureTheory Confidence Schedule
open scoped PathPrinting.GraphFlow Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

def alphabet (n k : ℕ) : (i : (Q.edgeMenu n k).Index) →
    Finset ((Q.edgeMenu n k).Answer i) := by
  intro i
  rcases i with t | ⟨j,r⟩
  · change Finset ℝ
    exact (Finset.range (n+1)).image (fun t : ℕ => (t : ℝ) / n)
  · change Finset (Option G.edgeSet)
    exact Finset.univ

theorem alphabet_card (n k : ℕ) (i : (Q.edgeMenu n k).Index) :
    (Q.alphabet n k i).card ≤ n + Fintype.card V ^ 2 + 1 := by
  obtain ⟨E,hE⟩ := GraphFlow.exists_orientation G
  have hinj : Function.Injective (fun e => (E.tail e,E.head e)) := by
    intro x y he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact Subtype.ext (by rw [← hE x,← hE y,h₁,h₂])
  have he : Fintype.card G.edgeSet ≤ (Fintype.card V)^2 := by
    simpa [sq] using Fintype.card_le_of_injective _ hinj
  rcases i with t | ⟨j,r⟩
  · have h := Finset.card_image_le (s := Finset.range (n+1))
      (f := fun t => (t : ℝ) / n)
    simp only [Finset.card_range] at h
    change ((Finset.range (n+1)).image (fun t : ℕ => (t : ℝ) / n)).card ≤ _
    omega
  · change (Finset.univ : Finset (Option G.edgeSet)).card ≤ _
    simp only [Finset.card_univ, Fintype.card_option]
    omega

private theorem mean_mem (n : ℕ) (x : Fin n → Bool) :
    meanOf x ∈ (Finset.range (n+1)).image (fun t : ℕ => (t : ℝ) / n) := by
  have h : hitsIn x ≤ n := by
    unfold hitsIn
    calc
      ∑ i, (x i).toNat ≤ ∑ _i : Fin n, 1 := by
        apply Finset.sum_le_sum
        intro i _
        cases x i <;> simp
      _ = n := by simp
  apply Finset.mem_image.mpr
  exact ⟨hitsIn x, Finset.mem_range.mpr (by omega), (meanOf_hits x).symm⟩

theorem alphabet_mem (n k : ℕ) (i : (Q.edgeMenu n k).Index)
    (x : (Q.edgeMenu n k).Answer i) (hx : x ∈ (Q.drawLaw n k i).support) :
    x ∈ Q.alphabet n k i := by
  rcases i with t | ⟨j,r⟩
  · change x ∈ (meanLaw (Q.mean t.2) (Q.mean_range t.2) n).support at hx
    change x ∈ ((bitsLaw (Q.mean t.2) (Q.mean_range t.2) n).map meanOf).support at hx
    obtain ⟨z,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    exact mean_mem n z
  · change x ∈ (Finset.univ : Finset (Option G.edgeSet))
    exact @Finset.mem_univ (Option G.edgeSet) _ x

theorem alphabet_display (n k : ℕ) (d : Q.Transcript n k)
    (i : (Q.edgeMenu n k).Index) :
    (Q.edgeMenu n k).read i (Q.display n k d) ∈ Q.alphabet n k i := by
  rcases i with t | ⟨j,r⟩
  · rw [display_left]
    exact mean_mem n (d.1 t)
  · rw [display_right]
    change d.2 j r ∈ (Finset.univ : Finset (Option G.edgeSet))
    exact Finset.mem_univ _

end PathPrinting.Forest.Search
