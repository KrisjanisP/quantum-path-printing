module

public import PathPrinting.AdmitTail
public import PathPrinting.AdmitProbe

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow MeasureTheory

local instance cutMeas {E : Type} : MeasurableSpace (Option E) := ⊤

variable {E V : Type} [Fintype E] [Fintype V] {D : SimpleGraph V} {x y : V}
  {p : D.Walk x y} {H q ε : ℝ} {n k : ℕ}

def lowerSet (f : E → ℝ) (v : ℝ) : Set E := {e | f e ≤ v}

/-- This function of the true edge scores is used for analysis only.
Its value on a null is irrelevant: the domain of the rank is `live`. -/
def truth (ω : ℕ → Option E) (f : E → ℝ) (i : ℕ) :=
  match ω i with
  | some e => f e
  | none => 0

theorem Ranked.mass {ν : Measure (Option E)} [IsProbabilityMeasure ν]
    {ω : ℕ → Option E} {f : E → ℝ} {v : ℝ}
    (h : Ranked (live ω n) k (truth ω f) v)
    (ht : (occurrences ω (lowTail ν f q) n).card < k) :
    q/2 ≤ ν.real (some '' lowerSet f v) := by
  by_contra! hsmall
  obtain ⟨t,hsub,hk,hv⟩ := h.attained
  have hang : t ⊆ occurrences ω (lowTail ν f q) n := by
    intro i hi
    obtain ⟨hn,e,_,he⟩ := mem_occurrences.mp (hsub hi)
    have hle : f e ≤ v := by simpa [truth,he] using hv i hi
    refine mem_occurrences.mpr ⟨hn,e,?_,he⟩
    exact lt_of_le_of_lt (measureReal_mono (Set.image_mono
      (show {a | f a ≤ f e} ⊆ lowerSet f v from fun _ ha => le_trans ha hle))) hsmall
  exact ht.not_ge (hk ▸ Finset.card_le_card hang)

def CutOK (p : D.Walk x y) (H q ε : ℝ) (ν : Measure (Option D.edgeSet)) :
    Option ℝ → Prop
  | none => False
  | some w => w ≤ H/(H+p.length) + ε ∧
      ∃ v, v ≤ w+ε ∧ q/2 ≤ ν.real (some '' lowerSet (deletionScore D x y H) v)

theorem rank_cut {ν : Measure (Option D.edgeSet)} [IsProbabilityMeasure ν]
    {ω : ℕ → Option D.edgeSet} {a : ℕ → ℝ}
    (hxy : x ≠ y) (hd : 0 < p.length) (hH : 0 < H)
    (hm : Counts p q n k ω)
    (ht : (occurrences ω (lowTail ν (deletionScore D x y H) q) n).card < k)
    (ha : Dial.Probed D x y H ε n ω a) :
    CutOK p H q ε ν (rankAt (live ω n) k a) := by
  let M := occurrences ω (costlyEdges p) n
  let f := deletionScore D x y H
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) ht
  have hsub : M ⊆ live ω n := by
    intro i hi
    obtain ⟨hn,e,_,he⟩ := mem_occurrences.mp hi
    exact mem_occurrences.mpr ⟨hn,e,Set.mem_univ _,he⟩
  have hcount : k ≤ M.card := by have := hm.1; unfold M; omega
  have hlive := hcount.trans (Finset.card_le_card hsub)
  obtain ⟨w,hw,he⟩ := rankAt_spec (live ω n) k a hk hlive
  obtain ⟨v,hv⟩ := ranked_exists (live ω n) k (truth ω f) hk hlive
  have hclose : |w-v| ≤ ε := by
    apply he.close hv
    intro i hi
    obtain ⟨hn,e,_,hi'⟩ := mem_occurrences.mp hi
    simpa [truth,hi',f,deletionScore] using score_close hxy (ha i hn e hi')
  have hvb : v ≤ H/(H+p.length) := by
    apply hv.least M hsub hcount
    intro i hi
    obtain ⟨_,e,hem,hi'⟩ := mem_occurrences.mp hi
    simpa [truth,hi',f] using mark_score p hd hH e hem
  rw [hw,CutOK]
  obtain ⟨hu,hl⟩ := abs_le.mp hclose
  exact ⟨by linarith,v,by linarith,hv.mass ht⟩

end PathPrinting.Electrical
