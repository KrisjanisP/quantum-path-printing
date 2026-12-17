module

public import PathPrinting.CoreEdges

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} {G D : SimpleGraph V} {s t x y a b : V} {S : Set V}

/-- Convexity for all simple paths, with no shortest-path hypothesis. -/
def Closed (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → ∀ ⦃p : G.Walk x y⦄, p.IsPath → ∀ v ∈ p.support, v ∈ S

theorem core_closed (G : SimpleGraph V) (s t : V) : Closed G {v | OnRoute G s t v} :=
  fun _ _ ha hb _ hp => on_path ha hb hp

theorem Block.closed [Finite V] (h : Block G S) : Closed G S :=
  fun _ _ ha hb _ hp => h.path ha hb hp

theorem Block.full [Finite V] (h : Block (core G s t) S) : Closed G S :=
  fun _ _ ha hb _ hp => h.stays le_rfl ha hb hp

/-- A gate is a point of S accessible without using an internal edge.
It is a projection even for vertices several edges off the set. -/
def Gate (G : SimpleGraph V) (S : Set V) (x a : V) : Prop :=
  a ∈ S ∧ (G.deleteEdges (inside G S)).Reachable x a

theorem Gate.self (G : SimpleGraph V) (hx : x ∈ S) : Gate G S x x :=
  ⟨hx,.rfl⟩

theorem Gate.step (h : Gate G S x a) (he : G.Adj x y) (hn : y ∉ S ∨ x ∉ S) :
    Gate G S y a := by
  have hr : (G.deleteEdges (inside G S)).Adj x y :=
    deleteEdges_adj.mpr ⟨he,by simp [he]; tauto⟩
  exact ⟨h.1,hr.symm.reachable.trans h.2⟩

theorem gate_exists (hr : G.Reachable x y) (hy : y ∈ S) : ∃ a, Gate G S x a := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact ⟨_,Gate.self G hy⟩
  | @cons u v y h p ih =>
    by_cases hu : u ∈ S
    · exact ⟨u,Gate.self G hu⟩
    obtain ⟨a,ha⟩ := ih hy
    exact ⟨a,ha.step h.symm (Or.inl hu)⟩

/-- Every component after removing the internal edges contains
at most one member of a closed set. -/
theorem Closed.attachment (hs : Closed G S) (ha : a ∈ S) (hb : b ∈ S)
    (h : (G.deleteEdges (inside G S)).Reachable a b) : a = b := by
  obtain ⟨p,hp⟩ := h.exists_isPath
  have hh := hs ha hb (hp.mapLe (G.deleteEdges_le _))
  rw [Walk.support_mapLe_eq_support] at hh
  cases p with
  | nil => rfl
  | @cons u v z he q =>
    obtain ⟨huv,hn⟩ := deleteEdges_adj.mp he
    exact (hn (inside_mk.mpr
      ⟨huv,ha,hh v (List.mem_cons_of_mem _ q.start_mem_support)⟩)).elim

theorem Gate.unique (h : Gate G S x a) (k : Gate G S x b) (hs : Closed G S) : a = b :=
  hs.attachment h.1 k.1 (h.2.symm.trans k.2)

theorem Gate.hit (h : Gate G S x a) (hs : Closed G S) {p : G.Walk x y}
    (hy : y ∈ S) : a ∈ p.support := by
  induction p with
  | nil => simpa using h.unique (Gate.self _ hy) hs
  | @cons u v y he q ih =>
    by_cases hu : u ∈ S
    · exact List.mem_cons.mpr (Or.inl (h.unique (Gate.self _ hu) hs))
    exact List.mem_cons_of_mem _ (ih (h.step he (Or.inr hu)) hy)

/-- Two different gates force a walk to visit the set. -/
theorem Gate.meet (h : Gate G S x a) (k : Gate G S y b) (hs : Closed G S)
    (hne : a ≠ b) (p : G.Walk x y) : ∃ v ∈ p.support, v ∈ S := by
  induction p with
  | nil => exact (hne (h.unique k hs)).elim
  | @cons u v y he q ih =>
    by_cases hu : u ∈ S
    · exact ⟨u,by simp,hu⟩
    obtain ⟨z,hz,hzs⟩ := ih (h.step he (Or.inr hu)) k
    exact ⟨z,List.mem_cons_of_mem _ hz,hzs⟩

end PathPrinting.Blocks
