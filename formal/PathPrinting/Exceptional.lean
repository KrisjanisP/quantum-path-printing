module

public import PathPrinting.ResidueCharge

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y a b : V}
  {p : G.Walk x y} {N : Net V G.edgeSet} {F : G.edgeSet → ℝ} {D B ξ : ℝ}

/-- In the current graph, distance from the left endpoint equals the
position on a shortest path. The whole certifying subwalk must be inside
the original interval, not just near the tail. -/
def Exceptional (p : G.Walk x y) (N : Net V G.edgeSet) (D B ξ : ℝ) (i : ℕ) :=
  ∃ (a b : V) (q : G.Walk a b) (Q : G.edgeSet → ℝ),
    q.IsSubwalk p ∧ Electric N a b Q ∧ ξ*B ≤ (q.length:ℝ)-energy Q ∧
      ∀ v ∈ q.support, |(G.dist x v:ℝ)-i| ≤ D*B

def exceptions (p : G.Walk x y) (N : Net V G.edgeSet) (D B ξ : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range p.length).filter (Exceptional p N D B ξ)

theorem mem_exceptions {i : ℕ} : i ∈ exceptions p N D B ξ ↔
    i < p.length ∧ Exceptional p N D B ξ i := by
  classical
  simp [exceptions]

theorem spaced_loss (ho : IsOrientation G N) (hp : p.IsPath) (hF : Electric N x y F)
    {I : Finset ℕ} (hi : I ⊆ exceptions p N D B ξ)
    (hs : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 2*D*B < |(i:ℝ)-j|) :
    I.card * (ξ*B) ≤ (p.length:ℝ)-energy F := by
  classical
  have hw (i : I) := (mem_exceptions.mp (hi i.property)).2
  unfold Exceptional at hw
  choose a b q Q hq hQ hl hwindow using hw
  have hdis : ∀ i ∈ I.attach, ∀ j ∈ I.attach, i ≠ j →
      (q i).edges.Disjoint (q j).edges := by
    intro i _ j _ hne
    apply List.disjoint_left.mpr
    rintro e hei hej
    obtain ⟨⟨u,v⟩,rfl⟩ := e.exists_rep
    have h1 := abs_le.mp (hwindow i u ((q i).fst_mem_support_of_mem_edges hei))
    have h2 := abs_le.mp (hwindow j u ((q j).fst_mem_support_of_mem_edges hej))
    have h := hs _ i.property _ j.property (fun h => hne (Subtype.ext h))
    exact (not_le.mpr h) (abs_le.mpr ⟨by linarith, by linarith⟩)
  obtain ⟨f,hf⟩ := hF.2
  apply le_trans _ (sum_deficits_le N ho p hp hF f hf I.attach a b q Q
    (fun i _ => hq i) hdis (fun i _ => hQ i))
  simpa using Finset.sum_le_sum (s := I.attach) (fun i _ => hl i)

theorem exception_count (ho : IsOrientation G N) (hp : p.length = G.dist x y)
    (hF : Electric N x y F) (hd : 0 ≤ D) (hb : 1 ≤ B) (ξ : ℝ) :
    ((exceptions p N D B ξ).card:ℝ)*ξ ≤ (2*D+1)*((p.length:ℝ)-energy F) := by
  have hh := p.isPath_of_length_eq_dist hp
  exact residue_charge _ hd hb (path_deficit_nonneg N ho p hh hF)
    (fun _ hi hs => spaced_loss ho hh hF hi hs)

theorem local_deficit (hp : p.length = G.dist x y)
    {i : ℕ} (hi : i < p.length) (hn : i ∉ exceptions p N D B ξ)
    {q : G.Walk a b} (hq : q.IsSubwalk p) (ht : p.getVert i ∈ q.support)
    (hl : (q.length:ℝ) ≤ D*B) {Q : G.edgeSet → ℝ} (hQ : Electric N a b Q) :
    (q.length:ℝ)-energy Q < ξ*B := by
  by_contra! h
  apply hn
  refine mem_exceptions.mpr ⟨hi,a,b,q,Q,hq,hQ,h,?_⟩
  obtain ⟨l,r,hlr,hr,ha,hb,hlen⟩ := subwalk_indices p q hq
  have hd (v : V) (hv : v ∈ q.support) : l ≤ G.dist x v ∧ G.dist x v ≤ r := by
    obtain ⟨k,hk,hk'⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    rw [← hk,segment_vertex p hp hlr hr q hq ha hb hk',prefix_dist p hp (by omega)]
    omega
  have hj := hd _ ht
  rw [prefix_dist p hp hi.le] at hj
  intro v hv
  have hg := hd v hv
  apply le_trans _ hl
  apply abs_le.mpr
  constructor
  · have hm : (i:ℝ) ≤ G.dist x v + (q.length:ℝ) := by
      exact_mod_cast (show i ≤ G.dist x v + q.length by omega)
    linarith
  · have hm : (G.dist x v:ℝ) ≤ i + (q.length:ℝ) := by
      exact_mod_cast (show G.dist x v ≤ i + q.length by omega)
    linarith

end PathPrinting.Electrical
