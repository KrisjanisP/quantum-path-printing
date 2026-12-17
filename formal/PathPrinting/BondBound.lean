module

public import PathPrinting.BondBlock
public import PathPrinting.BondLayer
public import PathPrinting.CoreEdges

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} {D : SimpleGraph V} {a b : V}

/-- Every crossing is used by a simple a-b path. Thus the cut and
its two families of connecting paths all lie in the new core. -/
theorem shore_across (hab : D.Reachable a b) (i : ℕ) :
    Across (core D a b) D (shore D a b i) a b := by
  intro x y he hx hy
  obtain ⟨_,_,⟨l,hl,hl'⟩,⟨r,hr,hr'⟩⟩ := shore_edge hab he hx hy
  let p := l.append (r.cons he)
  have hp : p.IsPath := by
    apply (Walk.isPath_append _ _).mpr
    refine ⟨hl,by simpa using hr,?_⟩
    simpa using (List.disjoint_left.mpr
      (fun z hz h => hl' z hz (hr' z h)) : l.support.Disjoint r.support)
  have hw (e : Sym2 V) (h : e ∈ p.edges) : e ∈ (core D a b).edgeSet :=
    core_edge.mpr ⟨p,hp,h⟩
  have heL : ∀ e ∈ l.edges, e ∈ (core D a b).edgeSet :=
    fun _ e => hw _ (by simp [p,e])
  have heR : ∀ e ∈ r.edges, e ∈ (core D a b).edgeSet :=
    fun _ e => hw _ (by simp [p,e])
  exact ⟨hw s(x,y) (by simp [p]),⟨l.transfer _ heL,by rwa [Walk.support_transfer]⟩,
    ⟨r.transfer _ heR,by rwa [Walk.support_transfer]⟩⟩

theorem shore_disjoint (hab : D.Reachable a b) :
    Pairwise fun i j : Fin (D.dist a b) =>
      Disjoint (boundary D (shore D a b i)) (boundary D (shore D a b j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro e hi hj
  obtain ⟨x,y,rfl,h,hx,hy⟩ := boundary_pair hi
  obtain ⟨u,v,he,k,hu,hv⟩ := boundary_pair hj
  obtain ⟨hx',hy',_⟩ := shore_edge hab h hx hy
  obtain ⟨hu',hv',_⟩ := shore_edge hab k hu hv
  apply hij
  apply Fin.ext
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

open Flow GraphFlow

/-- Use one edge-disjoint cut per unit of distance. The rank bound
is needed only for individual blocks, even when the path spans many. -/
theorem Bounded.energy [Fintype V] {w : ℕ} (hw : Bounded (core D a b) w)
    (hab : D.Reachable a b) (N : Net V D.edgeSet) (hN : IsOrientation D N)
    {f : D.edgeSet → ℝ} (hf : UnitFlow N a b f) :
    (D.dist a b : ℝ) ≤ (w + 1 : ℕ) * Flow.energy f :=
  bond_energy N hN hf (fun i => shore D a b i)
    (fun _ => shore_left _ _ _ _) (fun i => shore_right i.isLt)
    (fun i => (shore_across hab i).small hw) (shore_disjoint hab)

end PathPrinting.Blocks
