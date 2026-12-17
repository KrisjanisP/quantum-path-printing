module

public import PathPrinting.InspectRates

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection.Sheet.Station
open Kruskal Electrical SimpleGraph Balls Paid Thin
variable {c : Sheet} {n : ℕ} {s : c.Station n} {z : c.Seed n}
    {G D : SimpleGraph (Fin n)} {a b x y : Fin n} {S : Set (Fin n)}

def RegularOrder (s : c.Station n) (D : SimpleGraph (Fin n)) (z : c.Seed n) :=
  SoundWires D c.w (birth s.mask z) c.r c.A c.l

theorem wires (s : c.Station n) (hf : c.Fits n) (D : SimpleGraph (Fin n)) :
    Meets (draw c.l (width n c.h)) (s.RegularOrder D) (c.tape n) (c.α n) := by
  apply draw_meets
  have h := s.law.wires hf.drift D c.w
  rw [Fintype.card_fin] at h
  exact h

theorem lost (s : c.Station n) (hf : c.Fits n) (e : Sym2 (Fin n)) (he : e ∈ D.edgeSet) :
    Meets (draw c.l (width n c.h)) (fun z => e ∈ ((s.order z).graph D).edgeSet)
      (c.tape n) (c.r^c.l) := by
  apply draw_meets
  apply le_trans _ (s.law.lost e c.l)
  apply chance_mono
  intro z hz
  change e ∉ ((deck s.mask c.h c.h z).graph D).edgeSet at hz
  rw [deck_graph _ _ _ hf.time hf.pins,absent he] at hz
  exact hz.not_gt

theorem live (s : c.Station n) (hf : c.Fits n) (h : Near D a b c.J) :
    Meets (draw c.l (width n c.h))
      (fun z => s.RegularOrder D z ∧ Near ((s.order z).graph D) a b c.J)
      (c.tape n) (c.α n+c.loss) := by
  have hr : 0 ≤ c.r := by linarith [s.law.rate.1]
  exact (s.wires hf D).also (survive (draw_runs D (fun _ => 1) _ _).2
    (pow_nonneg hr _) (s.lost hf) h)

variable [NeZero n] {p : (tree ((s.order z).graph D) (s.order z).key).Walk a b}

theorem bands (hf : c.Fits n) (hw : Bounded (core G x y) c.w) (hs : Block (core G x y) S)
    (hd : D ≤ G) (ha : a ∈ S) (hb : b ∈ S) (hr : s.RegularOrder D z) (hp : p.IsPath) :
    (s.chart z).Bands c.l p ∧ p.length ≤ c.L := by
  have ht := (tree_le ((s.order z).graph D) (s.order z).key).trans ((s.order z).sub D)
  have stay := hs.stays (ht.trans hd) ha hb hp
  have hbatch := deck_batches D s.mask z hf.time hf.pins
  have top (e) (he : e ∈ p.edges) : (s.order z).key e < cut c c.l := by
    have h := edgeSet_mono (tree_le _ _) (p.edges_subset_edgeSet he)
    rw [Deck.graph,below,edgeSet_deleteEdges] at h
    exact lt_of_not_ge h.2
  have hpiece : (s.chart z).Bands c.l p := by
    refine ⟨hp,hbatch.zero,?_,top,c.size_pos,?_⟩
    · exact fun _ _ h => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
    intro j hj u v q hq he
    have hu := stay u (hq.support_subset q.start_mem_support)
    have hv := stay v (hq.support_subset q.end_mem_support)
    have hsup := hs.suppressed hw hd hu hv (q.reachable.mono ht)
    obtain ⟨hl,hh⟩ := piece_bounds hr hsup ht (Walk.isPath_of_isSubwalk hq hp)
      s.law.rate.1 hj hbatch.compare he
    exact ⟨hl.trans (Nat.mul_le_mul_left _ (le_up _)),hh⟩
  have hlevel : c.l-1+1 = c.l := Nat.sub_add_cancel hf.positive
  have he (e) (hm : e ∈ p.edges) : (s.chart z).key e < (s.chart z).cut (c.l-1+1) :=
    hlevel.symm ▸ top e hm
  exact ⟨hpiece,(hpiece.pieces (c.l-1) (by omega) p p.isSubwalk_rfl he).1.trans
    (c.size_le _ (by omega))⟩

end PathPrinting.Blocks.Inspection.Sheet.Station
