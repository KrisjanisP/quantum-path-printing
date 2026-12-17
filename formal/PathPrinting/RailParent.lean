module

public import PathPrinting.LongChain

@[expose] public section
namespace PathPrinting.Hidden.Rail

open SimpleGraph

/-- Distinct heights on edges and at most one lower neighbor rule out cycles. -/
theorem rank_forest {V : Type} [Fintype V] (G : SimpleGraph V) (height : V → ℕ)
    (hne : ∀ u v, G.Adj u v → height u ≠ height v)
    (one : ∀ u v w, G.Adj u v → G.Adj u w →
      height v < height u → height w < height u → v = w) : G.IsAcyclic := by
  classical
  intro v c hc
  obtain ⟨u, hu, hmax⟩ :=
    Finset.exists_max_image c.support.toFinset height ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  have hu' := List.mem_toFinset.mp hu
  let p := c.rotate u hu'
  have hp : p.IsCycle := hc.rotate hu'
  have lower (w : V) (hw : w ∈ p.support) (huw : G.Adj u w) : height w < height u :=
    lt_of_le_of_ne (hmax w (List.mem_toFinset.mpr ((c.mem_support_rotate_iff u hu').mp hw)))
      (hne u w huw).symm
  have hs : G.Adj u p.snd := p.adj_snd hp.not_nil
  have ht : G.Adj u p.penultimate := (p.adj_penultimate hp.not_nil).symm
  exact hp.snd_ne_penultimate (one u p.snd p.penultimate hs ht
    (lower p.snd (p.getVert_mem_support _) hs) (lower p.penultimate (p.getVert_mem_support _) ht))

/-- The two same-side forests remain acyclic with at most one cross edge. -/
theorem bridge_forest {V : Type} [Fintype V] (G : SimpleGraph V) (height : V → ℕ)
    (side : V → Bool) (a b : V) (ha : side a ≠ side b)
    (cross : ∀ u v, G.Adj u v → side u ≠ side v → (u = a ∧ v = b) ∨ (u = b ∧ v = a))
    (hne : ∀ u v, G.Adj u v → side u = side v → height u ≠ height v)
    (one : ∀ u v w, G.Adj u v → G.Adj u w → side u = side v → side u = side w →
      height v < height u → height w < height u → v = w) : G.IsAcyclic := by
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ side u = side v
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hH : H.IsAcyclic := rank_forest H height
    (fun u v h => hne u v h.1 h.2)
    (fun u v w hv hw => one u v w hv.1 hw.1 hv.2 hw.2)
  have same {u v : V} (p : H.Walk u v) : side u = side v := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact h.2.trans ih
  have hn : ¬ H.Reachable a b := fun ⟨p⟩ => ha (same p)
  have hle : G ≤ H ⊔ edge a b := by
    intro u v huv
    apply (sup_adj H (edge a b) u v).mpr
    by_cases h : side u = side v
    · exact Or.inl ⟨huv, h⟩
    · exact Or.inr ((edge_adj a b u v).mpr ⟨cross u v huv h, huv.ne⟩)
  exact (hH.sup_edge_of_not_reachable hn).anti hle

end PathPrinting.Hidden.Rail
