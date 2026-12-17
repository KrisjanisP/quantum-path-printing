module

public import PathPrinting.MaskPath

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin
open Kruskal SimpleGraph Finset SeedWalk

variable {Ω : Type} {n m d l w a X H J N : ℕ} {D G : SimpleGraph (Fin n)}
    {x y : Fin n} {b : Ω → Sym2 (Fin n) → Bool} {r ν δ : ℝ}

theorem deck_graph (D : SimpleGraph (Fin n)) (b : Ω → Sym2 (Fin n) → Bool)
    (z : Fin l → Ω) (hl : l < 2^m) (hn : n ≤ 2^d) :
    (deck b m d z).graph D = below D (birth b z) l := by
  ext i j
  simp only [Deck.graph,below_adj,deck_prefix b z hl hn]

variable [NeZero n]

theorem deck_batches (D : SimpleGraph (Fin n)) (b : Ω → Sym2 (Fin n) → Bool)
    (z : Fin l → Ω) (hl : l < 2^m) (hn : n ≤ 2^d) :
    Batches D (birth b z) (deck b m d z).key (fun j => j*2^d*2^d) l := by
  refine ⟨(deck_fits _ _ hn _).inj,by simp,fun j e => ?_⟩
  have he := (birth_le b z e).trans_lt hl
  simpa only [deck,Fin.val_ofNat,Nat.mod_eq_of_lt he] using
    code_prefix hn (fun i => Fin.ofNat (2^m) (birth b z i)) e j

omit [NeZero n] in
theorem deck_puncture (G : SimpleGraph (Fin n)) (u : Fin n) (b : Ω → Sym2 (Fin n) → Bool)
    (z : Fin l → Ω) (hl : l < 2^m) (hn : n ≤ 2^d) :
    puncture ((deck b m d z).graph G) u = below (puncture G u) (birth b z) l := by
  rw [deck_graph _ _ _ hl hn]
  ext i j
  simp only [puncture,below_adj,deleteEdges_adj]
  tauto

variable [Fintype Ω] [Nonempty Ω]

/-- Uniform bounds for every pair in the original core. The radius
J is an upper bound on the pair's distance in the retained graph. -/
theorem Layer.routes (h : Layer b r ν δ a) (hw : Bounded (core G x y) w)
    (hd : D ≤ G) (hl : 8*l*ν ≤ 1) (hs : (1-r+ν)*(3*w+1:ℝ) ≤ 1/2)
    (hm : l < 2^m) (hn : n ≤ 2^d) (hx : 1 ≤ r^l*X)
    (hh : limit l a w X J ≤ H) (hN : height l a w ≤ N) :
    chance {z : Fin l → Ω |
      ¬ Routes G x y ((deck b m d z).graph D) (deck b m d z).key J H N} ≤ allRisk n w l δ := by
  have he := h.all_pairs hw hd hl hs
  rw [Fintype.card_fin] at he
  apply le_trans _ he
  apply chance_mono
  intro z hz hg
  apply hz
  rw [deck_graph D b z hm hn]
  exact AllPairs.routes hg hw hd (deck_batches _ _ _ hm hn) h.rate hx hh hN

/-- For the first tree, the threshold J comes from the original
graph, not from a promise about what survives in this sample. -/
theorem Layer.first (h : Layer b r ν δ a) (hw : Bounded (core G x y) w)
    (hj : Near G x y J) (hl : 8*l*ν ≤ 1) (hs : (1-r+ν)*(3*w+1:ℝ) ≤ 1/2)
    (hm : l < 2^m) (hn : n ≤ 2^d) (hx : 1 ≤ r^l*X)
    (hh : limit l a w X J ≤ H) (hN : height l a w ≤ N) :
    chance {z : Fin l → Ω |
      ¬ FirstRoute ((deck b m d z).graph G) (deck b m d z).key x y H N} ≤ allRisk n w l δ := by
  have he := h.all_pairs hw le_rfl hl hs
  rw [Fintype.card_fin] at he
  apply le_trans _ he
  apply chance_mono
  intro z hz hg
  apply hz
  rw [deck_graph G b z hm hn]
  intro hr
  obtain ⟨p,hp⟩ := (spanning (key := (deck b m d z).key) |>.mpr hr).exists_isPath
  obtain ⟨q,hq⟩ := hj
  obtain ⟨u,hu⟩ := q.reachable.exists_isPath
  obtain ⟨hl,hd⟩ := AllPairs.route hg hw le_rfl (deck_batches G b z hm hn) h.rate hx
    ⟨u,hu,u.start_mem_support⟩ ⟨u,hu,u.end_mem_support⟩ hp
  exact ⟨p,hp,hl.trans ((span_mono ((dist_le q).trans hq)).trans hh),hd.mono hN⟩

end PathPrinting.Blocks.Thin
