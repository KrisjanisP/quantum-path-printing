module

public import PathPrinting.MaskMass
public import PathPrinting.MaskGood

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph

theorem Depth.mono {V : Type} {T : SimpleGraph V} {key : Sym2 V → ℕ} {a b : V}
    {n m : ℕ} {p : T.Walk a b} (h : Depth key n p) (hm : n ≤ m) : Depth key m p := by
  induction n generalizing a b m with
  | zero =>
    exact depth_length key ((Walk.length_eq_zero_iff.mpr h).trans_le (Nat.zero_le _))
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      intro u v l he r hp hl hr
      obtain ⟨h₁,h₂⟩ := h l he r hp hl hr
      exact ⟨ih h₁ (by omega),ih h₂ (by omega)⟩

end PathPrinting.Blocks.Kruskal

namespace PathPrinting.Blocks.Thin
open Kruskal SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V} {s t x y : V}
    {key f : Sym2 V → ℕ} {cut : ℕ → ℕ} {l w a X n J H : ℕ} {r : ℝ}
    {p : (tree (below D f l) key).Walk s t}

def height (l a w : ℕ) := l * width a w (slack l a)
def limit (l a w X d : ℕ) := span l w (slack l a) X d

/-- Every subwalk has its own block chain. This removes the need
to handle partial blocks or to union bound over random intervals. -/
theorem Batches.depth (h : Batches D f key cut l) (hp : p.IsPath)
    (hw : Bounded (core G x y) w) (hd : D ≤ G) (hr : 1/2 ≤ r)
    (hs : OnRoute G x y s) (ht : OnRoute G x y t) (hall : AllPairs G x y D f r l a) :
    Depth key (height l a w) p := by
  have hl := (h.at_step hp le_rfl).mp (p.reachable.mono (tree_le _ _))
  apply batch_depth h.zero (fun e he => (h.compare _ _).mpr (hl e he))
  intro j hj u v q hq hq'
  have hsub := (tree_le (below D f l) key).trans (below_le _ _ _)
  have hin := path_vertices (hsub.trans hd) hs ht hp
  have hu := hin u (hq.support_subset q.start_mem_support)
  have hv := hin v (hq.support_subset q.end_mem_support)
  have hc := hall hu hv
  exact h.batch (Walk.isPath_of_isSubwalk hq hp) (hw.inherit hd hu hv) hr hc.rods hc.few hj hq'

/-- The length uses distance in the graph *before* thinning, even
when the fixed shortest path is broken by the order. -/
theorem AllPairs.route (h : AllPairs G x y D f r l a)
    (hw : Bounded (core G x y) w) (hd : D ≤ G) (hb : Batches D f key cut l)
    (hr : r ∈ Set.Icc (1/2:ℝ) 1) (hx : 1 ≤ r^l*X)
    (hs : OnRoute G x y s) (ht : OnRoute G x y t) (hp : p.IsPath) :
    p.length ≤ limit l a w X (D.dist s t) ∧ Depth key (height l a w) p := by
  have hc := h hs ht
  obtain ⟨q,hq,hl,hr'⟩ := hc.path
    (p.reachable.mono ((tree_le _ _).trans (below_le _ _ _)))
  exact ⟨hl ▸ hb.length hp (hw.inherit hd hs ht) hr hx hc.rods hq hr',
    hb.depth hp hw hd hr.1 hs ht h⟩

theorem AllPairs.routes (h : AllPairs G x y D f r l a)
    (hw : Bounded (core G x y) w) (hd : D ≤ G) (hb : Batches D f key cut l)
    (hr : r ∈ Set.Icc (1/2:ℝ) 1) (hx : 1 ≤ r^l*X)
    (hh : limit l a w X J ≤ H) (hn : height l a w ≤ n) :
    Routes G x y (below D f l) key J H n := by
  intro s t hs ht hst hj
  obtain ⟨p,hp⟩ := (spanning (key := key) |>.mpr hst).exists_isPath
  obtain ⟨hl,hdep⟩ := h.route hw hd hb hr hx hs ht hp
  obtain ⟨q,_,he⟩ := hst.exists_path_of_dist
  have he' : D.dist s t ≤ J :=
    (dist_le (q.mapLe (below_le _ _ _))).trans ((Walk.length_mapLe _ _).trans_le (he.trans_le hj))
  exact ⟨p,hp,hl.trans ((span_mono he').trans hh),hdep.mono hn⟩

end PathPrinting.Blocks.Thin
