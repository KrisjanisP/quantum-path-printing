module

public import PathPrinting.ContestBackup
public import PathPrinting.OrientRow

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow

variable {V : Type} [Fintype V] {D G : SimpleGraph V} {s t x y u v : V}
  {o : G.Walk s t} {p : D.Walk x y} {R : Rules} {μ : ℝ}

theorem Split.children (h : Split D x y R (u,v)) (hp : Witness p μ)
    (hm : 0 < μ) (hm' : μ ≤ 1) (hd : D ≤ G)
    (ho : o.length = G.dist s t) (hw : (p.mapLe hd).IsSubwalk o) :
    ∃ (_adj : D.Adj u v) (l : (D.deleteEdges {s(u,v)}).Walk x u)
      (r : (D.deleteEdges {s(u,v)}).Walk v y) (o' : G.Walk s t),
      Witness l μ ∧ Witness r μ ∧ l.length+1+r.length = p.length ∧
      (l.length:ℝ) ≤ (1-margin R.q R.γ)*p.length ∧
      (r.length:ℝ) ≤ (1-margin R.q R.γ)*p.length ∧
      o'.length = G.dist s t ∧
      (l.mapLe ((D.deleteEdges_le _).trans hd)).IsSubwalk o' ∧
      (r.mapLe ((D.deleteEdges_le _).trans hd)).IsSubwalk o' := by
  obtain ⟨q,hq,k,hstep,hbal⟩ := h
  have adj : D.Adj u v := by
    rcases hstep with ⟨hk,hu,hv⟩
    simpa only [hu, hv] using q.adj_getVert_succ hk
  obtain ⟨l,r,a,b,hl,hr,hlen,_,hopt,_⟩ :=
    change_split_on_optimum hd o ho p q hp hm hm' hw hq adj (hstep.forward adj)
  let joined := (l.mapLe (D.deleteEdges_le _)).append
    (Walk.cons adj (r.mapLe (D.deleteEdges_le _)))
  have hj : joined.length = D.dist x y := by
    simp only [joined, Walk.length_append, Walk.length_cons, Walk.length_mapLe]
    have := hp.1
    omega
  have hls : (l.mapLe (D.deleteEdges_le _)).IsSubwalk joined :=
    Walk.isSubwalk_of_append_left rfl
  have hrs : (r.mapLe (D.deleteEdges_le _)).IsSubwalk joined := by
    exact (Walk.isSubwalk_cons _ _).trans (Walk.isSubwalk_of_append_right rfl)
  have hld := length_eq_dist_of_subwalk hj hls
  have hidx := hstep.dist hq
  have hlk : l.length = k := by simpa [hidx.1] using hld
  have hqplen : q.length = p.length := hq.trans hp.1.symm
  have hb₁ := hbal.2.1
  have hb₂ := hbal.2.2
  rw [hqplen] at hb₁ hb₂
  have hk : k < p.length := hqplen ▸ hstep.1
  have hc : ((p.length-k:ℕ):ℝ) = (p.length:ℝ)-k := by
    rw [Nat.cast_sub (by omega)]
  rw [hc] at hb₂
  rw [Nat.cast_add, Nat.cast_one] at hb₁
  have hlreal : (l.length:ℝ) = k := by exact_mod_cast hlk
  have hsum : (l.length:ℝ)+1+r.length = p.length := by exact_mod_cast hlen
  have hwhole : (joined.mapLe hd).IsSubwalk ((a.append (joined.mapLe hd)).append b) :=
    ⟨a,b,rfl⟩
  have map_sub {z w : V} {i : D.Walk z w} (hi : i.IsSubwalk joined) :
      (i.mapLe hd).IsSubwalk (joined.mapLe hd) := by
    obtain ⟨c,d,he⟩ := hi
    refine ⟨c.mapLe hd,d.mapLe hd,?_⟩
    simpa using congrArg (fun z => z.mapLe hd) he
  have map_comp {z w : V} (i : (D.deleteEdges {s(u,v)}).Walk z w) :
      (i.mapLe (D.deleteEdges_le _)).mapLe hd =
        i.mapLe ((D.deleteEdges_le _).trans hd) := by
    induction i with
    | nil => rfl
    | cons h i ih => simp [Walk.mapLe, ih]
  refine ⟨adj,l,r,_,hl,hr,hlen,?_,?_,hopt,?_,?_⟩
  · rw [hlreal]; nlinarith
  · nlinarith
  · simpa only [map_comp] using (map_sub hls).trans hwhole
  · simpa only [map_comp] using (map_sub hrs).trans hwhole

end PathPrinting.Electrical
