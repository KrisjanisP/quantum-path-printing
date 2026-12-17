module

public import PathPrinting.Exceptional
public import PathPrinting.Noncentral
public import PathPrinting.BandDraw

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
  {p : G.Walk x y} {N : Net V G.edgeSet} {F : G.edgeSet → ℝ} {D B ξ q : ℝ}

def indexed (p : G.Walk x y) (I : Finset ℕ) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter fun e => ∃ k ∈ I, e.val = s(p.getVert k, p.getVert (k+1))

theorem indexed_card (p : G.Walk x y) (I : Finset ℕ) : (indexed p I).card ≤ I.card := by
  classical
  have hs : (indexed p I).image Subtype.val ⊆
      I.image (fun k => s(p.getVert k, p.getVert (k+1))) := by
    rintro e he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨k,hk,h⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.mem_image.mpr ⟨k,hk,h.symm⟩
  rw [← Finset.card_image_of_injective (indexed p I) Subtype.val_injective]
  exact (Finset.card_le_card hs).trans Finset.card_image_le

def spoiled (p : G.Walk x y) (N : Net V G.edgeSet) (D B ξ q : ℝ) : Finset G.edgeSet := by
  classical
  exact outside p ∪ (noncentral p (q/1024) ∪ indexed p (exceptions p N D B ξ))

def Central (p : G.Walk x y) (q : ℝ) (k : ℕ) :=
  k < p.length ∧ q/1024*p.length ≤ (k+1:ℕ) ∧ q/1024*p.length ≤ (p.length-k:ℕ)

theorem usable {e : G.edgeSet} (h : e ∉ spoiled p N D B ξ q) :
    e.val ∈ p.edges ∧ ∃ k, Central p q k ∧ k ∉ exceptions p N D B ξ ∧
      e.val = s(p.getVert k, p.getVert (k+1)) := by
  classical
  have hm : e.val ∈ p.edges := by
    by_contra hn
    exact h (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  obtain ⟨k,hk,he⟩ := edge_index p hm
  refine ⟨hm,k,⟨hk,?_⟩,?_,he.symm⟩
  · by_contra! hbad
    apply h
    exact Finset.mem_union_right _ (Finset.mem_union_left _
      ((mem_noncentral _ _ _).mpr ⟨k,hk,he.symm, or_iff_not_imp_left.mpr
        (fun hn => hbad (le_of_not_gt hn))⟩))
  · intro hn
    exact h (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,hn,he.symm⟩)))

theorem small_exceptions (ho : IsOrientation G N) (hp : p.length = G.dist x y)
    (hF : Electric N x y F) (hd : 0 ≤ D) (hb : 1 ≤ B) (hξ : 0 < ξ)
    (hs : (2*D+1)*((p.length:ℝ)-energy F) ≤ q/16*p.length*ξ) :
    ((indexed p (exceptions p N D B ξ)).card:ℝ) ≤ q/16*p.length := by
  apply (Nat.cast_le.mpr (indexed_card _ _)).trans
  exact le_of_mul_le_mul_right ((exception_count ho hp hF hd hb ξ).trans hs) hξ

end PathPrinting.Electrical
