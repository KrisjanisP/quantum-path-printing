module

public import PathPrinting.BondBound
public import PathPrinting.BondRank
public import PathPrinting.BallScore

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph GraphFlow
variable {V : Type*} [Fintype V] {G D : SimpleGraph V} {s t a b : V} {w : ℕ}

/-- The minimum-energy formulation also covers equal pins. In that case
the minimum and the distance both vanish. -/
theorem Bounded.all_pairs (hw : Bounded (core G s t) w) (h : D ≤ G)
    (ha : OnRoute G s t a) (hb : OnRoute G s t b) (hab : D.Reachable a b)
    (N : Flow.Net V D.edgeSet) (hN : IsOrientation D N) :
    ∃ f, Flow.Electric N a b f ∧ Flow.energy f ≤ (D.dist a b : ℝ) ∧
      (D.dist a b : ℝ) ≤ (w+1:ℝ)*Flow.energy f := by
  obtain ⟨p,hp,hl⟩ := hab.exists_path_of_dist
  obtain ⟨f,hf,he⟩ := exists_electric_le_path D N hN p hp
  rw [hl] at he
  refine ⟨f,hf,he,?_⟩
  simpa only [Nat.cast_add,Nat.cast_one] using (hw.inherit h ha hb).energy hab N hN hf.1

/-- In every surviving graph, including after vertex isolation, the
distance is within a factor w+1 of resistance. This uses only the rank
bound on the original terminal core. -/
theorem Bounded.distance (hw : Bounded (core G s t) w) (h : D ≤ G)
    (ha : OnRoute G s t a) (hb : OnRoute G s t b)
    (hne : a ≠ b) (hab : D.Reachable a b) :
    ∃ r, IsResistance D a b r ∧ r ≤ (D.dist a b : ℝ) ∧ (D.dist a b : ℝ) ≤ (w+1:ℝ)*r := by
  obtain ⟨N,hN⟩ := exists_orientation D
  obtain ⟨f,hf,he,hd⟩ := hw.all_pairs h ha hb hab N hN
  exact ⟨_,electric_resistance N hN hne hf,he,hd⟩

theorem Bounded.rank_distance (hw : Bounded (core G s t) w) (h : D ≤ G)
    (ha : OnRoute G s t a) (hb : OnRoute G s t b)
    {r : ℝ} (hr : IsResistance D a b r) : (D.dist a b : ℝ) ≤ (w+1:ℝ)*r := by
  have hab : D.Reachable a b := by
    by_contra hn
    have := hr.2.2 (r+1) (resistanceGE_unreachable hn (by linarith [hr.1]))
    linarith
  obtain ⟨_,hd,_,he⟩ := hw.distance h ha hb hr.2.1.distinct hab
  exact he.trans (mul_le_mul_of_nonneg_left (hr.2.2 _ hd.2.1) (by positivity))

/-- A small-resistance answer supplies a short simple witness in D.
Use D with all edges incident to a vertex removed for an avoiding route. -/
theorem Bounded.witness (hw : Bounded (core G s t) w) (h : D ≤ G)
    (ha : OnRoute G s t a) (hb : OnRoute G s t b) (hne : a ≠ b)
    {L : ℝ} (hl : 0 < L) (hs : ¬ ResistanceGE D a b L) :
    ∃ p : D.Walk a b, p.IsPath ∧ (p.length : ℝ) < (w+1:ℝ)*L ∧
      ∀ v ∈ p.support, OnRoute G s t v := by
  have hab : D.Reachable a b := by
    by_contra hn
    exact hs (resistanceGE_unreachable hn hl)
  obtain ⟨p,hp,he⟩ := hab.exists_path_of_dist
  obtain ⟨r,hr,_,hd⟩ := hw.distance h ha hb hne hab
  have hlt : r < L := by
    by_contra! hle
    obtain ⟨u,hu,hen⟩ := hr.2.1
    exact hs ⟨u,hu,(mul_le_mul_of_nonneg_right hle (PathEnergy.energy_nonneg D u)).trans hen⟩
  refine ⟨p,hp,?_,path_vertices h ha hb hp⟩
  rw [he]
  exact hd.trans_lt (mul_lt_mul_of_pos_left hlt (by positivity))

end PathPrinting.Blocks
