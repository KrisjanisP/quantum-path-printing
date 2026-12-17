module

public import PathPrinting.ExceptionalRow

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
  {p : G.Walk x y} {N : Net V G.edgeSet} {D ξ q B : ℝ} {n k K : ℕ}
  {ω : ℕ → Option G.edgeSet} {a : ℕ → ℕ → ℝ} {t : Finset ℕ}

def Protected (p : G.Walk x y) (N : Net V G.edgeSet) (e : G.edgeSet)
    (D B ξ q M : ℝ) (i : ℕ) :=
  Central p q i ∧ i ∉ exceptions p N D B ξ ∧ e.val = s(p.getVert i,p.getVert (i+1)) ∧
    ∀ r, BypassValue (G.deleteEdges {e.val}) (N.tail e) (N.head e) r →
      B/8 ≤ cappedBypass M r

def Candidate (p : G.Walk x y) (N : Net V G.edgeSet) (D B ξ q M : ℝ)
    (t : Finset ℕ) (ω : ℕ → Option G.edgeSet) :=
  ∃ j ∈ t, ∃ e, ω j = some e ∧ ∃ i, Protected p N e D B ξ q M i

theorem Scarce.retained (h : Scarce p N D ξ q K n k ω)
    (ht : Top (live ω n) t (scoreAt K a) k) (m : ℕ)
    (hB : B = 4*scoreAt K a m)
    (hb : ∀ j ∈ t, ∀ e : G.edgeSet, ω j = some e → e.val ∈ p.edges →
      ∀ r, BypassValue (G.deleteEdges {e.val}) (N.tail e) (N.head e) r →
        B/8 ≤ cappedBypass ((2:ℝ)^K) r) :
    Candidate p N D B ξ q ((2:ℝ)^K) t ω := by
  have hcount : (occurrences ω (spoiled p N D B ξ q) n).card < k := by
    rw [hB]
    exact h _ (firstIndex_le K (smallAt a m))
  by_contra hn
  have hsub : t ⊆ occurrences ω (spoiled p N D B ξ q) n := by
    intro j hj
    obtain ⟨hj',e,_,he⟩ := mem_occurrences.mp (ht.1 hj)
    refine mem_occurrences.mpr ⟨hj',e,?_,he⟩
    by_contra hbad
    obtain ⟨hmem,i,hi,ho,heq⟩ := usable hbad
    exact hn ⟨j,hj,e,he,i,hi,ho,heq,hb j hj e he hmem⟩
  exact (not_le.mpr hcount) (ht.2.1 ▸ Finset.card_le_card hsub)

/-- Every tie choice of a tested row has a well-defined scale. The
scale is selected before the conditional existence claim is used. -/
def Pool (p : G.Walk x y) (N : Net V G.edgeSet) (D ξ q R ε : ℝ)
    (K n k : ℕ) (ω : ℕ → Option G.edgeSet) :=
  ∀ a, Tested N p ω n K ε a →
    (∃ t, Top (live ω n) t (scoreAt K a) k) ∧
    ∀ t, Top (live ω n) t (scoreAt K a) k →
      ∃ m ∈ t, (∀ i ∈ t, scoreAt K a m ≤ scoreAt K a i) ∧
        max 1 ((p.length:ℝ)-R) ≤ 4*scoreAt K a m ∧
        ((p.length:ℝ)-R ≤ lightRate q D ξ*p.length →
          Candidate p N D (4*scoreAt K a m) ξ q ((2:ℝ)^K) t ω)

end PathPrinting.Electrical
