module

public import PathPrinting.MaskRoute

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin
open Kruskal SimpleGraph Finset SeedWalk

def enlargedRisk (n w l : ℕ) (δ : ℝ) :=
  (n:ℝ)*allRisk n w l δ + allRisk n w l δ

theorem enlargedRisk_nonneg {n w l : ℕ} {δ : ℝ} (hd : 0 ≤ δ) : 0 ≤ enlargedRisk n w l δ :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (allRisk_nonneg hd)) (allRisk_nonneg hd)

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {n m d l w a X H J N R L : ℕ}
    [NeZero n] {G : SimpleGraph (Fin n)} {x y : Fin n}
    {b : Ω → Sym2 (Fin n) → Bool} {r ν δ : ℝ}

/-- The restored forest and all single-vertex deletions share the
same key. The probabilities refer to the unconditioned full tape. -/
theorem Layer.limits (h : Layer b r ν δ a) (hw : Bounded (core G x y) w)
    (hl : 8*l*ν ≤ 1) (hs : (1-r+ν)*(3*w+1:ℝ) ≤ 1/2)
    (hm : l < 2^m) (hn : n ≤ 2^d) (hx : 1 ≤ r^l*X)
    (hb : limit l a w X J ≤ R) (hh : limit l a w X (L+R) ≤ H) (hr : R ≤ H)
    (hN : height l a w ≤ N) :
    chance {z : Fin l → Ω |
      ¬ Limits G ((deck b m d z).graph G) x y (deck b m d z).key L J R H N} ≤
      enlargedRisk n w l δ := by
  let P (u : Fin n) (z : Fin l → Ω) :=
    Routes G x y (puncture ((deck b m d z).graph G) u) (deck b m d z).key J R N
  have hp (u : Fin n) (_ : u ∈ univ) : chance {z | ¬ P u z} ≤ allRisk n w l δ := by
    have he (z : Fin l → Ω) : puncture ((deck b m d z).graph G) u =
        (deck b m d z).graph (puncture G u) :=
      (deck_puncture _ _ _ _ hm hn).trans (deck_graph _ _ _ hm hn).symm
    simp only [P,he]
    exact h.routes hw (show puncture G u ≤ G from G.deleteEdges_le _) hl hs hm hn hx hb hN
  have h₁ := chance_forall univ P hp
  rw [card_univ,Fintype.card_fin] at h₁
  apply le_trans _ (chance_both h₁ (h.routes hw le_rfl hl hs hm hn hx hh hN))
  exact chance_mono fun _ h h' => h ⟨fun u => h'.1 u (mem_univ _),h'.2,hr⟩

end PathPrinting.Blocks.Thin
