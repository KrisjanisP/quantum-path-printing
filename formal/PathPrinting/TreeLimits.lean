module

public import PathPrinting.TreeZone
public import PathPrinting.TreeRoute

@[expose] public section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Electrical Balls Paid
variable {V : Type} {G D : SimpleGraph V} {key : Sym2 V → ℕ} {a b x y z u o t : V}
    {n d H M J L R : ℕ} {A : ℝ} {decode : ℕ → V × V}
    {c : V → ℕ} {P : Settings} {i : Fin (P.clocks+1)}

theorem OnRoute_reverse (h : OnRoute G x y u) : OnRoute G y x u := by
  obtain ⟨p,hp,hm⟩ := h
  exact ⟨p.reverse,hp.reverse,by simpa using hm⟩

theorem core_reverse (G : SimpleGraph V) (x y : V) : core G y x = core G x y := by
  have le (u v : V) : core G u v ≤ core G v u :=
    fun _ _ h => ⟨h.1,OnRoute_reverse h.2.1,OnRoute_reverse h.2.2⟩
  exact le_antisymm (le _ _) (le _ _)

theorem Routes.flip (h : Routes G x y D key J H n) : Routes G y x D key J H n :=
  fun _ _ hu hv => h (OnRoute_reverse hu) (OnRoute_reverse hv)

theorem Limits.flip (h : Limits G D x y key L J R H n) : Limits G D y x key L J R H n :=
  ⟨fun z => (h.detour z).flip,h.first.flip,h.large⟩

variable [Fintype V] [DecidableEq V]

theorem Routes.segment (hr : Routes G x y D key J H n) (h : Tuned G o t c M P i A)
    (hd : D ≤ G) (hc : Fits D key d decode) (hh : 1 ≤ H) (he : 5*P.θ < 1/24)
    (ha : OnRoute G x y a) (hb : OnRoute G x y b) (hs : Near D a b J)
    {l : ℕ} (hnear : Near G o a l) (hm : l+H ≤ M) :
    ∃ p : (tree D key).Walk a b, Ready key (pivot d decode (query P c H i D key))
      ((d+1:ℝ)*A) ((d+1:ℝ)*P.η) n p := by
  obtain ⟨w,hw⟩ := hs
  obtain ⟨p,hp,hl,hn⟩ := hr ha hb w.reachable ((dist_le w).trans hw)
  exact ⟨p,prepared h hd hc hh (by omega) he hp hl
    (hnear.inside ((tree_le D key).trans hd) hl hm) hn⟩

/-- In the first forest the three pairwise paths may be longer
than the avoiding path. Use the order guarantee again on those pairs. -/
theorem Limits.frame {p : (tree D key).Walk x y} {q : (tree (puncture D z) key).Walk x y}
    (hr : Limits G D x y key L J R H n) (h : Tuned G o t c M P i A) (hd : D ≤ G)
    (hc : Fits D key d decode) (hh : 1 ≤ H) (he : 5*P.θ < 1/24)
    (hnear : Near G o x L) (hm : L+L+R+H ≤ M) (hp : p.IsPath) (hl : p.length ≤ L)
    (hz : z ∈ p.support) (hq : q.IsPath) (hr' : q.length ≤ R) (hu : u ∈ q.support) :
    Frame D key (pivot d decode (query P c H i D key)) ((d+1:ℝ)*A) ((d+1:ℝ)*P.η) (3*n) x z u := by
  obtain ⟨hx,hz,hu,hxz,hxu,hzu⟩ := neighborhood hd hp hl hz hq hr' hu
  obtain ⟨l,pl⟩ := hr.first.segment h hd hc hh he hx hz (hxz.mono le_rfl (by omega))
    hnear (by omega)
  obtain ⟨m,pm⟩ := hr.first.segment h hd hc hh he hz hu hzu
    (hnear.trans (hxz.mono hd le_rfl)) (by omega)
  obtain ⟨r,pr⟩ := hr.first.segment h hd hc hh he hu hx (hxu.symm.mono le_rfl (by omega))
    (hnear.trans (hxu.mono hd le_rfl)) (by omega)
  exact ⟨n,n,n,l,m,r,by omega,pl,pm,pr⟩

end PathPrinting.Blocks.Kruskal
