module

public import PathPrinting.InspectFirst
public import PathPrinting.InspectWires
public import PathPrinting.MaskParams

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open Kruskal Thin SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] {T D G : SimpleGraph V}
    {key f : Sym2 V → ℕ} {cut : ℕ → ℕ} {s t x y : V}
    {j l w A : ℕ} {r : ℝ} {p : T.Walk x y}

/-- In a single original block, suppress the core of the two ends of
the current piece. Every cable traversed by the piece is then whole.
This avoids selecting intervals after observing their restoration times. -/
theorem piece_bounds (h : SoundWires D w f r A l) (hs : Suppressed D x y w)
    (ht : T ≤ D) (hp : p.IsPath) (hr : 1/2 ≤ r) (hj : j < l)
    (hc : ∀ i e, key e < cut i ↔ f e < i)
    (he : ∀ e ∈ p.edges, key e < cut (j+1)) :
    p.length ≤ 2^(j+1)*((3*w+1)*A) ∧ high key (cut j) p ≤ (3*w+1)*(5*A) := by
  have hr' : 0 ≤ r := by linarith
  have ready (F : Finset (Sym2 V)) (hF : Regular f r A l F) (hf : ∀ e ∈ F, e ∈ p.edges) :=
    hF.cleared hr hj (fun e hm => (hc _ _).mp (he _ (hf e hm)))
  constructor
  · have hl : r^(j+1)*p.edges.toFinset.card ≤ ((3*w+1:ℕ):ℝ)*A := by
      refine h.cost hs ht hp (by positivity) (by positivity) _
        (fun _ hm => List.mem_toFinset.mp hm) ?_
      intro F hF hf
      exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card inter_subset_right))
        (by positivity)) (ready F hF hf).1
    rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup,Walk.length_edges] at hl
    have hlow := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hr (j+1))
      (Nat.cast_nonneg (α := ℝ) p.length)
    have hlen := hlow.trans hl
    rw [one_div_pow,one_div,inv_mul_le_iff₀ (by positivity)] at hlen
    exact_mod_cast hlen
  · let E := p.edges.toFinset.filter (fun e => cut j ≤ key e)
    have hb : (1:ℝ)*E.card ≤ ((3*w+1:ℕ):ℝ)*(5*A:ℕ) := by
      refine h.cost hs ht hp (by norm_num) (by positivity) _
        (fun _ hm => List.mem_toFinset.mp (mem_filter.mp hm).1) ?_
      intro F hF hf
      rw [one_mul,Nat.cast_le]
      apply le_trans _ (ready F hF hf).2
      apply card_le_card
      intro e hm
      obtain ⟨he,hf⟩ := mem_inter.mp hm
      exact mem_filter.mpr ⟨hf,le_of_not_gt fun h' =>
        (mem_filter.mp he).2.not_gt ((hc _ _).mpr h')⟩
    rw [one_mul] at hb
    exact_mod_cast hb

end PathPrinting.Blocks.Inspection
