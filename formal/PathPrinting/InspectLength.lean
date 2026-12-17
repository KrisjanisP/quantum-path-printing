module

public import PathPrinting.InspectOrder

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open Kruskal Thin SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] {T D G : SimpleGraph V}
    {key f : Sym2 V → ℕ} {cut : ℕ → ℕ} {a b : V}
    {j l w A : ℕ} {r : ℝ} {p : T.Walk a b}

/-- No upper cutoff on the route: count *all* level-j holes in a
subwalk, even ones created many levels earlier in the descent. -/
theorem hole_count (h : SoundWires D w f r A l) (hs : Suppressed D a b w)
    (ht : T ≤ D) (hp : p.IsPath) (hj : j ≤ l)
    (hd : r^j * 2^j ≤ 2) (hc : ∀ i e, key e < cut i ↔ f e < i) :
    (1+high key (cut j) p)*2^j ≤ 2^j + (3*w+1)*(A*2^j+4*p.length) := by
  let E := p.edges.toFinset.filter (fun e => cut j ≤ key e)
  have hh : (2:ℝ)^j*E.card ≤ ((3*w+1:ℕ):ℝ)*((A:ℝ)*2^j+4*p.length) := by
    refine h.cost hs ht hp (by positivity) (by positivity) _
      (fun _ hm => List.mem_toFinset.mp (mem_filter.mp hm).1) ?_
    intro F hF hf
    have hsub : E ∩ F ⊆ pending f j F := by
      intro e hm
      obtain ⟨he,hf⟩ := mem_inter.mp hm
      exact mem_filter.mpr ⟨hf,le_of_not_gt fun h' =>
        (mem_filter.mp he).2.not_gt ((hc _ _).mpr h')⟩
    have hlen : F.card ≤ p.length := by
      have hF' : F ⊆ p.edges.toFinset := fun e he => List.mem_toFinset.mpr (hf e he)
      rw [← Walk.length_edges p]
      exact (card_le_card hF').trans (List.toFinset_card_le _)
    have h₁ := (Nat.cast_le.mpr (card_le_card hsub)).trans (hF j hj).1
    apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (2:ℝ)^j)).trans
    linarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) F.card),
      (Nat.cast_le (α := ℝ)).mpr hlen]
  rw [add_mul,one_mul,mul_comm (high _ _ _)]
  exact Nat.add_le_add_left (by exact_mod_cast hh) _

namespace Sheet
variable {c : Sheet} {n i U : ℕ}

def volume (c : Sheet) (U : ℕ) := 1+(3*c.w+1)*(c.A+8*c.K*U)

theorem volume_bound {m L q : ℕ} (h : (1+q)*2^(i+1) ≤
      2^(i+1) + (3*c.w+1)*(c.A*2^(i+1)+4*m))
    (hi : c.size i ≤ L) (hm : m ≤ 2*U*L) :
    (1+q)*c.size i ≤ c.volume U*L := by
  calc
    _ ≤ (2^(i+1)+(3*c.w+1)*(c.A*2^(i+1)+4*m))*c.K := by
      rw [size,← mul_assoc]
      exact Nat.mul_le_mul_right _ h
    _ = c.size i + (3*c.w+1)*(c.A*c.size i+4*c.K*m) := by unfold size; ring
    _ ≤ L + (3*c.w+1)*(c.A*L+4*c.K*(2*U*L)) := by gcongr
    _ = c.volume U*L := by unfold volume; ring

namespace Station
variable [NeZero n] {s : c.Station n} {z : c.Seed n}
    {G D : SimpleGraph (Fin n)} {a b x y : Fin n} {S : Set (Fin n)}
    {p : (tree ((s.order z).graph D) (s.order z).key).Walk a b}

theorem density (hf : c.Fits n) (hw : Bounded (core G x y) c.w) (hs : Block (core G x y) S)
    (hd : D ≤ G) (ha : a ∈ S) (hb : b ∈ S) (hr : s.RegularOrder D z) (hp : p.IsPath)
    (hi : i < c.l) {u v} (q : (tree ((s.order z).graph D) (s.order z).key).Walk u v)
    (hq : q.IsSubwalk p) {L : ℕ} (hl : c.size i ≤ L) (hm : q.length ≤ 2*U*L) :
    (1+high (s.chart z).key ((s.chart z).cut (i+1)) q)*c.size i ≤ c.volume U*L := by
  have ht := (tree_le ((s.order z).graph D) (s.order z).key).trans ((s.order z).sub D)
  have stay := hs.stays (ht.trans hd) ha hb hp
  have hu := stay u (hq.support_subset q.start_mem_support)
  have hv := stay v (hq.support_subset q.end_mem_support)
  have hsup := hs.suppressed hw hd hu hv (q.reachable.mono ht)
  have hbatch := deck_batches D s.mask z hf.time hf.pins
  exact volume_bound (hole_count hr hsup ht (Walk.isPath_of_isSubwalk hq hp)
    hi (hf.decay (i+1) hi) hbatch.compare) hl hm

end Station
end Sheet
end PathPrinting.Blocks.Inspection
