module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} {G H : SimpleGraph V} {S T : Set V} {x y z : V}

/-- Connectivity witnessed by a walk all of whose vertices belong to S. -/
def Link (G : SimpleGraph V) (S : Set V) (x y : V) : Prop :=
  ∃ p : G.Walk x y, ∀ v ∈ p.support, v ∈ S

theorem Link.refl (G : SimpleGraph V) (hx : x ∈ S) : Link G S x x :=
  ⟨.nil,by simpa using hx⟩

theorem Link.edge (h : G.Adj x y) (hx : x ∈ S) (hy : y ∈ S) : Link G S x y :=
  ⟨.cons h .nil,by simp [hx,hy]⟩

theorem Link.symm (h : Link G S x y) : Link G S y x := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.reverse,by simpa using hp⟩

theorem Link.trans (h : Link G S x y) (k : Link G S y z) : Link G S x z := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p.append q,fun v hv => ((Walk.mem_support_append_iff _ _).mp hv).elim (hp v) (hq v)⟩

theorem Link.mono (h : Link G S x y) (hst : S ⊆ T) : Link G T x y := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun v hv => hst (hp v hv)⟩

theorem Link.replace (h : Link G S x y)
    (f : ∀ ⦃u v⦄, u ∈ S → v ∈ S → G.Adj u v → Link H S u v) : Link H S x y := by
  obtain ⟨p,hp⟩ := h
  induction p with
  | nil => exact Link.refl _ (hp _ (by simp))
  | @cons u v w huv p ih =>
    have hq : ∀ z ∈ p.support, z ∈ S := fun z hz => hp z (List.mem_cons_of_mem _ hz)
    exact (f (hp u (by simp)) (hq v p.start_mem_support) huv).trans (ih hq)

theorem Link.simple (h : Link G S x y) :
    ∃ p : G.Walk x y, p.IsPath ∧ ∀ v ∈ p.support, v ∈ S := by
  classical
  obtain ⟨p,hp⟩ := h
  exact ⟨p.bypass,p.bypass_isPath,fun v hv => hp v (p.support_bypass_subset_support hv)⟩

/-- No deletion of at most one vertex separates two surviving members.
Paths may initially go anywhere in G. -/
def Together (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ U : Set V, U.Subsingleton →
    ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ∉ U → y ∉ U → Link G Uᶜ x y

/-- The intrinsic version, using only the induced subgraph on S. -/
def Robust (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ U : Set V, U.Subsingleton →
    ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ∉ U → y ∉ U → Link G (S \ U) x y

/-- Maximal biconnected vertex sets, counting a bridge as a block. -/
def Block (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Nontrivial ∧ Maximal (Robust G) S

theorem Robust.together (h : Robust G S) : Together G S :=
  fun U hu _ _ hx hy hxu hyu => (h U hu hx hy hxu hyu).mono fun _ hv => hv.2

theorem Robust.link (h : Robust G S) (hx : x ∈ S) (hy : y ∈ S) : Link G S x y :=
  (h ∅ Set.subsingleton_empty hx hy (by simp) (by simp)).mono fun _ hv => hv.1

theorem Together.mono (h : Together G S) (ht : T ⊆ S) : Together G T :=
  fun U hu _ _ hx hy => h U hu (ht hx) (ht hy)

theorem Together.join (h : Together G S) (k : Together G T) (hi : (S ∩ T).Nontrivial) :
    Together G (S ∪ T) := by
  intro U hu
  obtain ⟨a,ha,b,hb,hab⟩ := hi
  obtain ⟨u,hs,ht,hn⟩ : ∃ u, u ∈ S ∧ u ∈ T ∧ u ∉ U := by
    by_cases h : a ∈ U
    · exact ⟨b,hb.1,hb.2,fun e => hab (hu h e)⟩
    · exact ⟨a,ha.1,ha.2,h⟩
  have f : ∀ ⦃v⦄, v ∈ S ∪ T → v ∉ U → Link G Uᶜ v u := by
    intro v hv hvu
    exact hv.elim (fun h' => h U hu h' hs hvu hn) (fun h' => k U hu h' ht hvu hn)
  exact fun _ _ hx hy hxu hyu => (f hx hxu).trans (f hy hyu).symm

end PathPrinting.Blocks
