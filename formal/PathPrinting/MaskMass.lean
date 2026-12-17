module

public import PathPrinting.MaskCost
public import PathPrinting.MaskSum

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin
open Kruskal SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s t : V}
    {key f : Sym2 V → ℕ} {cut : ℕ → ℕ} {l w A X : ℕ} {r : ℝ}
    {p : (tree (below G f l) key).Walk s t} {q : G.Walk s t}

def span (l w A X d : ℕ) := l*((A*X+4*d)*(3*w+1)*A)

/-- Sum by the last restoration in a block, rather than dyadic
length bins. Only the reference path and fixed wires need estimates. -/
theorem Batches.length (h : Batches G f key cut l) (hp : p.IsPath)
    (hw : Bounded (core G s t) w) (hr : r ∈ Set.Icc (1/2:ℝ) 1) (hx : 1 ≤ r^l*X)
    (hc : Rods G s t f r A l) (hq : q.IsPath) (hs : Regular f r A l q.edges.toFinset) :
    p.length ≤ span l w A X q.length := by
  have hr' : 0 ≤ r := by linarith [hr.1]
  obtain ⟨g,hg⟩ := h.assign hp
  have ht := (tree_le (below G f l) key).trans (below_le _ _ _)
  rw [← Walk.length_edges p,← List.toFinset_card_of_nodup hp.isTrail.edges_nodup]
  apply length_sum (f := g) hr hx _ (fun e he => (hg e (List.mem_toFinset.mp he)).1)
  intro j hj
  have hcount : ((closed G s t (below G f j)).card:ℝ) ≤ A+2*r^j*q.length := by
    have h₁ := (hs j hj.le).1
    rw [List.toFinset_card_of_nodup hq.isTrail.edges_nodup,Walk.length_edges] at h₁
    exact (Nat.cast_le.mpr (charge_path hq)).trans h₁
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcount (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  apply hc.cost hw ht hp (by positivity) (by positivity)
  · intro e he
    obtain ⟨he,hj⟩ := mem_filter.mp he
    have he := List.mem_toFinset.mp he
    exact ⟨he,hj ▸ (hg _ he).2⟩
  · intro F hF hf
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card inter_subset_right))
      (by positivity)).trans (hF.cleared hr.1 hj hf).1

theorem span_mono {d J : ℕ} (h : d ≤ J) : span l w A X d ≤ span l w A X J := by
  unfold span
  gcongr

end PathPrinting.Blocks.Thin
