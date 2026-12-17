module

public import PathPrinting.OrientMeter
public import PathPrinting.OrientCost

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open SimpleGraph Flow GraphFlow Paid Balls Forest

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y u v : V}
  {p : D.Walk x y} {e : D.edgeSet} {H L : ℕ} {T η ζ Z : ℝ} {C : Dial V}
  (h : Tuned G x y C.c L C.P C.i T) (hd : D ≤ G)
include h hd

/-- In the large-resistance branch the source is itself a possible
tail. Give it signal one without asking the distinct-pin estimator. -/
theorem tail_read (hH : 1 ≤ H) (hL : H ≤ L)
    (hx : ClockReuse.Ball G x x L) (hu : ClockReuse.Ball G x u L) :
    Meets (ratio C.P C.c H C.i D x u)
      (fun z => (x = u → z = 1) ∧ (x ≠ u → Accurate D x u H (5*C.P.θ) z)) T C.P.η := by
  unfold ratio
  split
  · rename_i he
    exact ret_meets ⟨fun _ => rfl,fun hn => (hn he).elim⟩ h.nonneg h.precision.risk.le
  · rename_i hn
    exact (h.read hd hH hL hx hu).weaken
      (fun _ hz => ⟨fun he => (hn he).elim,fun _ => hz⟩) le_rfl le_rfl

theorem orient_meets (hp : p.length = D.dist x y)
    (he : e.val = s(u,v)) (adj : D.Adj u v) (hm : e.val ∈ p.edges)
    (hl : p.length ≤ H) (hH : 1 ≤ H) (hL : 16*H ≤ L) (herr : 5*C.P.θ < 1/24)
    (hZ : IsResistance D x y Z) (hgap : η*p.length < (p.length:ℝ)-Z)
    (hnear : ResistanceGE (D.deleteEdges {e.val}) x y ((1-ζ)*p.length))
    (hz : 2*ζ ≤ η) (ht : 192*H*(5*C.P.θ) ≤ (η-ζ)*p.length) :
    Meets (C.orient D x y u v H e) (Directed p u v) (7*T) (7*C.P.η) := by
  have hin := inside_walk hd p (by omega : p.length ≤ L)
  have hx := hin x p.start_mem_support
  have hy := hin y p.end_mem_support
  have hu := hin u (Walk.mem_support_iff_exists_mem_edges.mpr
    (Or.inr ⟨e.val,hm,by simp [he]⟩))
  have hη := h.precision.risk
  have hs := p.isPath_of_length_eq_dist hp
  have ho := Search.net_ok D
  have hxy := hZ.2.1.distinct
  have hsub := (D.deleteEdges_le {e.val}).trans hd
  have hpos : (0:ℝ) < H := by exact_mod_cast hH
  rw [show 7*T = T+6*T by ring, show 7*C.P.η = C.P.η+6*C.P.η by ring]
  apply (h.read hsub (by omega : 1 ≤ 4*H) (by omega) hx hy).seq (by positivity)
  intro a ha
  push_cast at ha
  split
  · rename_i hlarge
    refine ((tail_read h hsub hH (by omega) hx hu).weaken (fun _ h' => h')
      (by linarith [h.nonneg] : T ≤ 6*T) (by linarith : C.P.η ≤ 6*C.P.η)).send ?_
    rintro b ⟨hb,hacc⟩
    exact far_direction ho hs he adj hm
      ⟨hxy,Nat.cast_le.mpr hl,hpos,herr,ha,fun _ _ => hacc⟩ hlarge hb
  · rename_i hsmall
    obtain ⟨z,hz',h0,hc⟩ :=
      small_flow ho hxy (by positivity) herr ha (lt_of_not_ge hsmall)
    exact compareEnds_meets h hd hs hin he adj hm hl hH hL ho
      ⟨z,hz',h0,by linarith⟩ hZ hgap hnear hz ht

/-- No assumption about proximity, reachability or direction is needed
to account for an occurrence lying on no optimum. -/
theorem orient_cost (hH : 1 ≤ H) (e : D.edgeSet) (u v : V) :
    Meets (C.orient D x y u v H e) (fun _ => True) (7*T) (7*C.P.η) := by
  have hη := h.precision.risk
  have hsub := (D.deleteEdges_le {e.val}).trans hd
  rw [show 7*T = T+6*T by ring, show 7*C.P.η = C.P.η+6*C.P.η by ring]
  apply (h.read_cost hsub (by omega : 1 ≤ 4*H) x y).seq (by positivity)
  intro a _
  split
  · exact ((h.ratio_cost hsub hH x u).weaken (fun _ hz => hz)
      (by linarith [h.nonneg] : T ≤ 6*T) (by linarith : C.P.η ≤ 6*C.P.η)).send
      (fun _ _ => trivial)
  · rw [show 6*T = 3*T+3*T by ring,show 6*C.P.η = 3*C.P.η+3*C.P.η by ring]
    have h16 : 1 ≤ 16*H := by omega
    apply (h.coordinate_cost hsub h16 x y u).seq (by positivity)
    intro b _
    exact (h.coordinate_cost hsub h16 x y v).send (fun _ _ => trivial)

end PathPrinting.Electrical.Dial
