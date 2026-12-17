module

public import PathPrinting.BatchMarks
public import PathPrinting.OccurrenceBatch
public import PathPrinting.TopBypass

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow
open scoped GraphFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
  {w : G.Walk x y} {N : Net V G.edgeSet} {F : G.edgeSet → ℝ}
  {n k K : ℕ} {ε : ℝ}

def live {E : Type*} (ω : ℕ → Option E) (n : ℕ) := occurrences ω Set.univ n

theorem mem_occurrences {E : Type*} {ω : ℕ → Option E} {s : Set E} {i : ℕ} :
    i ∈ occurrences ω s n ↔ i < n ∧ ∃ e ∈ s, ω i = some e := by
  classical
  simp [occurrences,eq_comm]

/-- The reading schedule and the order statistic see only the trial
number and the estimates, never the witness or its marks. -/
def smallAt (a : ℕ → ℕ → ℝ) (i j : ℕ) : Bool := by
  classical
  exact decide (5/12 < a i j)

def scoreAt (K : ℕ) (a : ℕ → ℕ → ℝ) (i : ℕ) := firstSmall K (smallAt a i)

def Tested (N : Net V G.edgeSet) (w : G.Walk x y) (ω : ℕ → Option G.edgeSet)
    (n K : ℕ) (ε : ℝ) (a : ℕ → ℕ → ℝ) :=
  ∀ i < n, ∀ e : G.edgeSet, ω i = some e → e.val ∈ w.edges →
    ∀ j ≤ firstIndex K (smallAt a i),
      Accurate (G.deleteEdges {e.val}) (N.tail e) (N.head e) ((2:ℝ)^j) ε (a i j)

/-- The selected threshold is valid for any tie breaking on sampled
occurrences. Non-witness edges can have arbitrary probe answers. -/
theorem batch_choice (hN : IsOrientation G N) (hw : w.IsPath) (hl : 0 < w.length)
    (hF : Electric N x y F) (hH : (w.length:ℝ) ≤ (2:ℝ)^K)
    (ω : ℕ → Option G.edgeSet) (a : ℕ → ℕ → ℝ)
    (hk : 0 < k) (hm : k ≤ (occurrences ω (costlyEdges w) n).card)
    (he : ε < 1/24) (ha : Tested N w ω n K ε a) :
    (∃ t, Top (live ω n) t (scoreAt K a) k) ∧
    ∀ t, Top (live ω n) t (scoreAt K a) k →
      ∃ m ∈ t, (∀ i ∈ t, scoreAt K a m ≤ scoreAt K a i) ∧
      max 1 ((w.length:ℝ)-energy F) ≤ 4*scoreAt K a m ∧
      ∀ i ∈ t, ∀ e : G.edgeSet, ω i = some e → e.val ∈ w.edges →
        ∀ r, BypassValue (G.deleteEdges {e.val}) (N.tail e) (N.head e) r →
          4*scoreAt K a m/8 ≤ cappedBypass ((2:ℝ)^K) r := by
  classical
  let M := occurrences ω (costlyEdges w) n
  have hsub : M ⊆ live ω n := by
    intro i hi
    obtain ⟨hi,e,_,he⟩ := mem_occurrences.mp hi
    exact mem_occurrences.mpr ⟨hi,e,Set.mem_univ _,he⟩
  refine ⟨exists_top _ _ _ (hm.trans (Finset.card_le_card hsub)),?_⟩
  intro t ht
  have hbound (i : ℕ) (hi : i < n) (e : G.edgeSet) (he' : ω i = some e)
      (hw' : e.val ∈ w.edges) (r : Option ℝ)
      (hr : BypassValue (G.deleteEdges {e.val}) (N.tail e) (N.head e) r) :
      cappedBypass ((2:ℝ)^K) r/3 ≤ scoreAt K a i ∧
        scoreAt K a i ≤ 2*cappedBypass ((2:ℝ)^K) r :=
    reading_bounds hr (a i) (smallAt a i) K he (ha i hi e he' hw')
      (by intros; simp [smallAt])
  have hmark : ∀ i ∈ M, ((w.length:ℝ)-energy F)/3 ≤ scoreAt K a i := by
    intro i hi
    obtain ⟨hi,e,hmem,he'⟩ := mem_occurrences.mp hi
    obtain ⟨r,hr⟩ := exists_bypassValue (G := G.deleteEdges {e.val}) (endpoints_ne hN e)
    have hmem' : e ∈ costlyEdges w := hmem
    have hw' := (Finset.mem_filter.mp hmem').2.1
    exact (div_le_div_of_nonneg_right (mark_bypass hN hw hl hF hmem' hH hr)
      (by norm_num)).trans (hbound i hi e he' hw' r hr).1
  obtain ⟨m,hm',hmin,hb⟩ := top_minimum _ _ _ _ _ _
    ht hk hsub hm (fun i _ => (firstSmall_bounds _ _).1) hmark
  refine ⟨m,hm',hmin,hb,?_⟩
  intro i hi e he' hw' r hr
  have hin := (mem_occurrences.mp (ht.1 hi)).1
  linarith [hmin i hi,(hbound i hin e he' hw' r hr).2]

end PathPrinting.Electrical
