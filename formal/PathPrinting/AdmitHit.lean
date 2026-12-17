module

public import PathPrinting.AdmitCut

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow

variable {V : Type} [Fintype V] {D : SimpleGraph V} {x y : V}
  {p : D.Walk x y} {H q ε ζ γ v w : ℝ} {n k : ℕ}

def centralEdge (p : D.Walk x y) (q : ℝ) (e : D.edgeSet) :=
  ∃ i, Central p q i ∧ e.val = s(p.getVert i,p.getVert (i+1))

theorem central_of_mem {e : D.edgeSet} (he : e.val ∈ p.edges)
    (hn : e ∉ noncentral p (q/1024)) : centralEdge p q e := by
  obtain ⟨i,hi,heq⟩ := edge_index p he
  refine ⟨i,⟨hi,?_⟩,heq.symm⟩
  by_contra! hbad
  exact hn ((mem_noncentral _ _ _).mpr ⟨i,hi,heq.symm,
    or_iff_not_imp_left.mpr fun h => hbad (le_of_not_gt h)⟩)

theorem central_hit {ω : ℕ → Option D.edgeSet}
    (hxy : x ≠ y) (hd : 0 < p.length) (hH : 0 < H)
    (hc : Counts p q n k ω)
    (hf : k ≤ 4*(occurrences ω (lowerSet (deletionScore D x y H) v) n).card) :
    ∃ i < n, ∃ e, ω i = some e ∧ centralEdge p q e ∧ deletionScore D x y H e ≤ v := by
  have hit (s : Set D.edgeSet) (hcount : k ≤ 4*(occurrences ω s n).card)
      (hs : ∀ e ∈ s, e.val ∈ p.edges ∧ deletionScore D x y H e ≤ v) :
      ∃ i < n, ∃ e, ω i = some e ∧ centralEdge p q e ∧ deletionScore D x y H e ≤ v := by
    have hnot : ¬ occurrences ω s n ⊆ occurrences ω (noncentral p (q/1024)) n := by
      intro h
      have := Finset.card_le_card h
      have := hc.2
      omega
    obtain ⟨i,hi,hbad⟩ := Finset.not_subset.mp hnot
    obtain ⟨hn,e,he,heq⟩ := mem_occurrences.mp hi
    obtain ⟨hp,hl⟩ := hs e he
    exact ⟨i,hn,e,heq,central_of_mem hp
      (fun hh => hbad (mem_occurrences.mpr ⟨hn,e,hh,heq⟩)),hl⟩
  by_cases hv : v < H/(H+p.length)
  · apply hit _ hf
    exact fun e he => ⟨low_on_path p hxy hH e (lt_of_le_of_lt he hv),he⟩
  · apply hit (costlyEdges p) (by have := hc.1; omega)
    intro e he
    classical
    exact ⟨(Finset.mem_filter.mp (show e ∈ costlyEdges p from he)).2.1,
      (mark_score p hd hH e he).trans (le_of_not_gt hv)⟩

/-- Threshold the new row in occurrence order. The returned array is a
law of contenders, without any assertion about storage. -/
def contenders {E : Type} (d : Fin n → Option E) (w ε : ℝ) (a : ℕ → ℝ)
    (i : Fin n) : Option E :=
  if a i.val ≤ w+2*ε then d i else none

def Admitted (p : D.Walk x y) (q ζ : ℝ) (z : Fin n → Option D.edgeSet) :=
  (∀ i e, z i = some e → ResistanceGE (D.deleteEdges {e.val}) x y ((1-ζ)*p.length)) ∧
    ∃ i e, z i = some e ∧ centralEdge p q e

theorem contenders_ok {d : Fin n → Option D.edgeSet} {a : ℕ → ℝ}
    (hxy : x ≠ y) (hd : 0 < p.length) (hg : 0 < γ) (hz : 0 < ζ) (hz' : ζ < 1)
    (hl : (p.length:ℝ) ≤ H) (hu : H ≤ 16*p.length/γ) (he : 4*ε < γ*ζ/64)
    (hw : w ≤ H/(H+p.length)+ε) (hv : v ≤ w+ε)
    (hc : Counts p q n k (batchStream d))
    (hf : k ≤ 4*(occurrences (batchStream d) (lowerSet (deletionScore D x y H) v) n).card)
    (ha : Dial.Probed D x y H ε n (batchStream d) a) :
    Admitted p q ζ (contenders d w ε a) := by
  have hd' : 0 < (p.length:ℝ) := by exact_mod_cast hd
  constructor
  · intro i e hi
    rw [contenders] at hi
    split at hi
    · have hread := ha i.val i.isLt e (by simpa [batchStream] using hi)
      exact admission_near hxy hd' hg hz hz' hl hu he hread (by linarith)
    · contradiction
  · obtain ⟨i,hi,e,hde,hm,hscore⟩ := central_hit hxy hd (hd'.trans_le hl) hc hf
    have hclose : |a i - deletionScore D x y H e| ≤ ε := score_close hxy (ha i hi e hde)
    have hle : a i ≤ w+2*ε := by linarith [(abs_le.mp hclose).2]
    exact ⟨⟨i,hi⟩,e,by simpa [contenders,hle,batchStream,hi] using hde,hm⟩

end PathPrinting.Electrical
