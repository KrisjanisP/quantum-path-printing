module

public import PathPrinting.MaskTrack
public import PathPrinting.MaskSites

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin
open SimpleGraph Kruskal SeedWalk

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {n l a w L K B m d : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}
    {W : Set (Fin n) → Finset (G.Walk x y)} {b : Ω → Sym2 (Fin n) → Bool}
    {r ν δ : ℝ}

/-- The two union bounds range over fixed blocks and their fixed witnesses. -/
theorem Layer.light (h : Layer b r ν δ a) (hl : 8*l*ν ≤ 1) (hw : Kit G x y w L K W)
    (hn : n ≤ 2^d) (hm : l < 2^m)
    (hb : (slack l a:ℝ)+2*r^l*((w+1)*(2*(128*L)):ℕ) ≤ B) :
    chance {z : Fin l → Ω | ¬ Light W B (deck b m d z)} ≤
      (n:ℝ)*((5*w+3:ℕ)*((l:ℝ)*δ)) := by
  classical
  have hr : 0 ≤ r := (by norm_num : (0:ℝ) ≤ 1/2).trans h.rate.1
  have hδ : 0 ≤ (l:ℝ)*δ := mul_nonneg (Nat.cast_nonneg _) h.risk
  let P (p : G.Walk x y) (z : Fin l → Ω) := (missed (deck b m d z) p).card ≤ B
  have witness (p : G.Walk x y) (hp : p.length ≤ (w+1)*(2*(128*L))) :
      chance {z | ¬ P p z} ≤ (l:ℝ)*δ := by
    apply le_trans _ (h.track hl p.edges.toFinset)
    apply chance_mono
    intro z hz hreg
    apply hz
    have he : missed (deck b m d z) p = pending (birth b z) l p.edges.toFinset := by
      ext e
      simp only [missed_spec, pending, Finset.mem_filter, List.mem_toFinset, ← not_lt]
      rw [deck_prefix b z hm hn e]
    have hcard : (p.edges.toFinset.card:ℝ) ≤ ((w+1)*(2*(128*L)):ℕ) :=
      Nat.cast_le.mpr (p.edges.toFinset_card_le.trans ((Walk.length_edges p).trans_le hp))
    have hcoef : 0 ≤ 2*r^l := mul_nonneg (by norm_num) (pow_nonneg hr _)
    have hb' : (slack l a:ℝ)+2*r^l*(p.edges.toFinset.card:ℝ) ≤ B :=
      (add_le_add_right (mul_le_mul_of_nonneg_left hcard hcoef) _).trans hb
    change (missed (deck b m d z) p).card ≤ B
    rw [he]
    exact Nat.cast_le.mp ((hreg l le_rfl).1.trans hb')
  have site (S : Set (Fin n)) (hS : S ∈ sites G x y) :
      chance {z | ¬ ∀ p ∈ W S, P p z} ≤ (5*w+3:ℕ)*((l:ℝ)*δ) := by
    obtain ⟨hc, hp, _⟩ := hw S (mem_collect.mp hS)
    exact (chance_forall (W S) P (fun p hmem => witness p (hp p hmem).2)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hδ)
  have hsites : ((sites G x y).card:ℝ) ≤ n :=
    Nat.cast_le.mpr (by simpa only [Fintype.card_fin] using sites_bound G x y)
  apply le_trans _ ((chance_forall (sites G x y) (fun S z => ∀ p ∈ W S, P p z) site).trans
    (mul_le_mul_of_nonneg_right hsites (mul_nonneg (Nat.cast_nonneg _) hδ)))
  apply chance_mono
  intro z hz hgood
  apply hz
  intro S hS
  exact hgood S (mem_collect.mpr hS)

end PathPrinting.Blocks.Thin
