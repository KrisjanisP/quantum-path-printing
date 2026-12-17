module

public import PathPrinting.SampleBatch
public import PathPrinting.BatchChoice
public import PathPrinting.RowRisk

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow Slots MeasureTheory
open scoped GraphFlow

def batchStream {E : Type*} {n : ℕ} (d : Fin n → Option E) (i : ℕ) : Option E :=
  if h : i < n then d ⟨i, h⟩ else none

local instance {E : Type} : MeasurableSpace (Option E) := ⊤

theorem sample_choice {V D : Type} [Fintype V] [Fintype D]
    {G : SimpleGraph V} (L : Layout V Bool G.edgeSet D) (hor : IsOrientation G L.G)
    {w : G.Walk (L.pin true) (L.pin false)} {μ γ ε δ r : ℝ} {n k K : ℕ}
    (hw : Witness w μ) (hl : 0 < w.length) (hm : 0 < μ) (hg : 0 < γ)
    (hH : (w.length : ℝ) ≤ (2:ℝ)^K) (hu : (2:ℝ)^K ≤ 16*w.length/γ)
    (J a : ℕ) (hJ : 2 ≤ J) {c : V → ℝ} (hv : L.Valid c ((2:ℝ)^K))
    (hc : ∀ v, 0 ≤ c v)
    (herr : 2*‖L.twoState ((2:ℝ)^K) J 1‖ + 2/(2:ℝ)^a ≤ ε)
    (he : ε ≤ quota μ γ/16) (he' : ε < 1/24) (hδ : 0 < δ)
    (hn : 1 ≤ quota μ γ*n)
    (hlog : Real.log (4/δ) ≤ 2*(n:ℝ)*(quota μ γ/16)^2)
    (hk : k = ⌈quota μ γ*n⌉₊)
    (hr : IsResistance G (L.pin true) (L.pin false) r) (cost : ℕ) :
    Paid.Meets (Confidence.chargedRow (L.edgeDraw J a hJ ((2:ℝ)^K)).toMeasure n cost)
      (fun d =>
        let ω := batchStream d
        Counts w (quota μ γ) n k ω ∧
        ∀ a' : ℕ → ℕ → ℝ, Tested L.G w ω n K ε a' →
          (∃ t, Top (live ω n) t (scoreAt K a') k) ∧
          ∀ t, Top (live ω n) t (scoreAt K a') k →
            ∃ m ∈ t, (∀ i ∈ t, scoreAt K a' m ≤ scoreAt K a' i) ∧
              max 1 ((w.length:ℝ)-r) ≤ 4*scoreAt K a' m ∧
              ∀ i ∈ t, ∀ e : G.edgeSet, ω i = some e → e.val ∈ w.edges →
                ∀ s, BypassValue (G.deleteEdges {e.val}) (L.G.tail e) (L.G.head e) s →
                  4*scoreAt K a' m/8 ≤ cappedBypass ((2:ℝ)^K) s)
      ((n:ℝ)*cost) δ := by
  classical
  have hp := w.isPath_of_length_eq_dist hw.1
  have hne {x y : V} (p : G.Walk x y) (hpath : p.IsPath) (hpos : 0 < p.length) :
      x ≠ y := by
    intro h
    subst y
    exact hpos.ne' (Walk.isPath_iff_nil.mp hpath).length_eq_zero
  have hxy := hne w hp hl
  obtain ⟨F,hF,_⟩ := exists_electric_le_path G L.G hor w hp
  have hres := electric_resistance L.G hor hxy hF
  have hre : r = energy F := le_antisymm (hres.2.2 _ hr.2.1) (hr.2.2 _ hres.2.1)
  have hkpos : 0 < k := by
    have hc := Nat.le_ceil (quota μ γ*n)
    rw [← hk] at hc
    have : (0:ℝ) < k := lt_of_lt_of_le (by linarith) hc
    exact_mod_cast this
  apply Confidence.chargedRow_meets
  apply (measureReal_mono ?_).trans (sample_batch L hor hw hl hm hg hH hu J a hJ hv hc herr he hδ hn hlog hk)
  intro ω hbad
  have hocc (s : Set G.edgeSet) :
      occurrences (batchStream (fun i : Fin n => ω i.val)) s n = occurrences ω s n := by
    ext i
    simp only [mem_occurrences]
    constructor <;> rintro ⟨hi,e,hes,heq⟩ <;>
      exact ⟨hi,e,hes,by simpa [batchStream, hi] using heq⟩
  change ¬ Counts w (quota μ γ) n k ω
  intro hcounts
  exfalso
  apply hbad
  have hcounts' : Counts w (quota μ γ) n k (batchStream (fun i : Fin n => ω i.val)) := by
    simpa [Counts, hocc] using hcounts
  refine ⟨hcounts', ?_⟩
  intro a' ha
  have hmark : k ≤ (occurrences (batchStream (fun i : Fin n => ω i.val)) (costlyEdges w) n).card := by
    have := hcounts'.1
    omega
  simpa only [hre] using batch_choice hor hp hl hF hH
    (batchStream (fun i : Fin n => ω i.val)) a' hkpos hmark he' ha

end PathPrinting.Electrical
