module

public import PathPrinting.ExceptionalMass
public import PathPrinting.BadOccurrence
public import PathPrinting.BatchRun
public import PathPrinting.FirstChance

@[expose] public section
noncomputable section
namespace PathPrinting
open SimpleGraph GraphFlow Flow Slots MeasureTheory Confidence

theorem Paid.Meets.also {A : Type} {p : Paid A} {P Q : A → Prop} {t δ η : ℝ}
    (h : Paid.Meets p P t δ) (k : Paid.Meets p Q t η) :
    Paid.Meets p (fun a => P a ∧ Q a) t (δ+η) := by
  have hs : {y : A × ℕ | ¬ ((P y.1 ∧ Q y.1) ∧ (y.2:ℝ) ≤ t)} ⊆
      {y | ¬ (P y.1 ∧ (y.2:ℝ) ≤ t)} ∪ {y | ¬ (Q y.1 ∧ (y.2:ℝ) ≤ t)} := by
    intro y
    simp only [Set.mem_ofPred, Set.mem_union]
    tauto
  exact (chance_mono hs).trans ((chance_union _ _ _).trans (add_le_add h k))

namespace Electrical
variable {V A : Type} [Fintype V] [Fintype A] {G : SimpleGraph V} {x y : V}
  {p : G.Walk x y} {N : Net V G.edgeSet} {F : G.edgeSet → ℝ} {D ξ q γ ε H δ : ℝ}
  {n k K : ℕ}

def selectionScale (j : ℕ) := 4*(2:ℝ)^j

def Scarce (p : G.Walk x y) (N : Net V G.edgeSet) (D ξ q : ℝ)
    (K n k : ℕ) (ω : ℕ → Option G.edgeSet) :=
  ∀ j ≤ K, (occurrences ω (spoiled p N D (selectionScale j) ξ q) n).card < k

local instance scarceOption {E : Type} : MeasurableSpace (Option E) := ⊤

theorem prefix_occurrences {E : Type*} (ω : ℕ → Option E) (s : Set E) (n : ℕ) :
    occurrences (batchStream (fun i : Fin n => ω i.val)) s n = occurrences ω s n := by
  ext i
  simp only [mem_occurrences]
  constructor <;> rintro ⟨hi,e,hes,heq⟩ <;>
    exact ⟨hi,e,hes,by simpa [batchStream,hi] using heq⟩

theorem scarce_row (L : Layout V Bool G.edgeSet A) (ho : IsOrientation G L.G)
    {p : G.Walk (L.pin true) (L.pin false)}
    (hp : p.length = G.dist (L.pin true) (L.pin false)) (hl : 0 < p.length)
    (hF : Electric L.G (L.pin true) (L.pin false) F)
    (hd : 0 ≤ D) (hξ : 0 < ξ) (hq : 0 < q)
    (hg : 0 < γ) (hH : (p.length:ℝ) ≤ H) (hu : H ≤ 16*p.length/γ)
    (J a : ℕ) (hJ : 2 ≤ J) {c : V → ℝ} (hv : L.Valid c H) (hc : ∀ v, 0 ≤ c v)
    (herr : 2*‖L.twoState H J 1‖ + 2/(2:ℝ)^a ≤ ε) (he : ε ≤ q/16)
    (hδ : 0 < δ) (hn : 0 < n) (hlog : Real.log (2/δ) ≤ 2*(n:ℝ)*(q/16)^2)
    (hk : k = ⌈q*n⌉₊) (K cost : ℕ) :
    Paid.Meets (chargedRow (L.edgeDraw J a hJ H).toMeasure n cost)
      (fun d => (p.length:ℝ)-energy F ≤ lightRate q D ξ*p.length →
        Scarce p L.G D ξ q K n k (batchStream d)) ((n:ℝ)*cost) (((K:ℝ)+1)*δ) := by
  classical
  apply chargedRow_meets
  by_cases hs : (p.length:ℝ)-energy F ≤ lightRate q D ξ*p.length
  · let S := fun j => (spoiled p L.G D (selectionScale j) ξ q : Set G.edgeSet)
    have hm (j : ℕ) (_ : j ∈ Finset.range (K+1)) :
        (L.edgeDraw J a hJ H).toMeasure.real (some '' S j) ≤ q/4 := by
      have hb : 1 ≤ selectionScale j := by
        unfold selectionScale
        linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)]
      exact spoiled_mass L ho hp hl hF hd hb hξ hq hs hg hH hu J a hJ hv hc herr he
    have hu' := bad_occurrence_union _ S (Finset.range (K+1)) q δ n k hq hδ hn hm hlog hk
    rw [Finset.card_range,Nat.cast_add,Nat.cast_one] at hu'
    apply (measureReal_mono ?_).trans hu'
    intro ω hw
    by_contra hn'
    apply hw
    intro _ j hj
    change (occurrences _ (S j) n).card < k
    rw [prefix_occurrences]
    exact lt_of_not_ge (fun h => hn' ⟨j,Finset.mem_range.mpr (by omega),h⟩)
  · simp only [hs,false_implies,not_true_eq_false,Set.ofPred_false,measureReal_empty]
    positivity

end Electrical
end PathPrinting
