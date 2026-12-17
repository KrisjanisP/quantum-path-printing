module

public import PathPrinting.TreeLimits
public import PathPrinting.TreePoll

@[expose] public section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Electrical Balls Paid

variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V} {key : Sym2 V → ℕ}
    {x y z o t : V} {n d H M K L R w : ℕ} {A : ℝ} {decode : ℕ → V × V}
    {c : V → ℕ} {P : Settings} {i : Fin (P.clocks+1)}

/-- The successful restored comparison gives the needed input to
the order bound for the graph with z isolated. -/
theorem Limits.advance {p : (tree D key).Walk x y}
    (hr : Limits G D x y key L ((w+1)*(2*K)) R H n)
    (h : Tuned G o t c M P i A) (hd : D ≤ G) (hw : Bounded (core G x y) w)
    (hc : Fits D key d decode) (hh : 1 ≤ H) (he : 5*P.θ < 1/24)
    (hnear : Near G o x L) (hm : L+L+R+H ≤ M) (hp : p.IsPath) (hl : p.length ≤ L)
    (hz : OnRoute (tree D key) x y z) (hne : x ≠ y) (hx : x ≠ z)
    (ht : Test (puncture D z) x y K true) :
    Meets (Kruskal.advance P c H i D key d decode n x y z)
      (fun m => ∃ a b, Move G (tree D key) x y z m a b) (fee d n*A) (fee d n*P.η) := by
  have pg := hp.mapLe ((tree_le D key).trans hd)
  have hx' : OnRoute G x y x := ⟨_,pg,Walk.start_mem_support _⟩
  have hy' : OnRoute G x y y := ⟨_,pg,Walk.end_mem_support _⟩
  have hsub : puncture D z ≤ G := (D.deleteEdges_le _).trans hd
  obtain ⟨hxy,hdist⟩ := ht.short hw hsub hx' hy'
  obtain ⟨q,hq,hql,hqn⟩ := hr.detour z hx' hy' hxy (by exact_mod_cast hdist)
  have hin := hnear.inside ((tree_le (puncture D z) key).trans hsub) hql (by omega : L+R ≤ M)
  exact advance_meets h hd hc hh (by omega) he hz hx hne hq (hql.trans hr.large) hin hqn
    (fun _ hu => hr.frame h hd hc hh he hnear hm hp hl ((on_unique (forest hc.inj) hp).mp hz)
      hq hql hu)

end PathPrinting.Blocks.Kruskal
