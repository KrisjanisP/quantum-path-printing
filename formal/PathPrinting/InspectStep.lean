module

public import PathPrinting.CrossTest
public import PathPrinting.Orient

@[expose] public section
noncomputable section

namespace PathPrinting.Blocks
open SimpleGraph

variable {V : Type} [Fintype V] {D : SimpleGraph V} {x y u v : V}

theorem inspect_step (l : D.Walk x u) (he : D.Adj u v) (r : D.Walk v y)
    {L : ℝ} {b : Bool} (hQ : (l.append (r.cons he)).IsPath)
    (hL : ((l.append (r.cons he)).length : ℝ) ≤ L)
    (ht : Test (D.deleteEdges {s(u,v)}) x y (4 * L) b) :
    (b = true → (D.deleteEdges {s(u,v)}).Reachable u v) ∧
      (b = false → ∀ p : D.Walk x y, p.length = D.dist x y →
        ∃ (l' : D.Walk x u) (r' : D.Walk v y), p = l'.append (r'.cons he)) := by
  have avoids {a c : V} (f : D.Walk x a) (h : D.Adj a c) (g : D.Walk c y)
      (hp : (f.append (g.cons h)).IsPath) :
      s(a,c) ∉ f.edges ∧ s(a,c) ∉ g.edges := by
    have hn := hp.isTrail.edges_nodup
    rw [Walk.edges_append, Walk.edges_cons] at hn
    have hd := List.nodup_append.mp hn
    exact ⟨fun hm => hd.2.2 _ hm _ (List.mem_cons_self ..) rfl, (List.nodup_cons.mp hd.2.1).1⟩
  obtain ⟨hl, hr⟩ := avoids l he r hQ
  constructor
  · intro hb
    have hxy := Test.yes (hb ▸ ht)
    exact ((l.toDeleteEdge _ hl).reverse.reachable.trans hxy).trans
      (r.toDeleteEdge _ hr).reverse.reachable
  · intro hb p hp
    have hparts : (l.length : ℝ) + ((r.length : ℝ) + 1) ≤ L := by
      simpa only [Walk.length_append, Walk.length_cons, Nat.cast_add, Nat.cast_one] using hL
    have hrL : (r.length : ℝ) ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) l.length]
    have hL0 : 0 ≤ L := (Nat.cast_nonneg _).trans hrL
    have hpL : (p.length : ℝ) ≤ L := by
      rw [hp]
      exact (Nat.cast_le.mpr (dist_le (l.append (r.cons he)))).trans hL
    have noShort (w : (D.deleteEdges {s(u,v)}).Walk x y) (hw : (w.length : ℝ) ≤ 4 * L) :
        False := Bool.false_ne_true (hb.symm.trans (ht.forced w hw))
    have hm : s(u,v) ∈ p.edges := by
      by_contra hn
      apply noShort (p.toDeleteEdge _ hn)
      simpa only [Walk.length_transfer] using (show (p.length : ℝ) ≤ 4 * L by linarith)
    obtain ⟨a, c, f, h, g, hs, heq⟩ := GraphFlow.split_edge p ⟨s(u,v), he⟩ hm
    change s(u,v) = s(a,c) at heq
    have ho := (Sym2.mk_eq_mk_iff (p := (u,v)) (q := (a,c))).mp heq
    simp only [Prod.mk.injEq, Prod.swap_prod_mk] at ho
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨f, g, hs⟩
    · have hpath : (f.append (g.cons h)).IsPath := hs ▸ p.isPath_of_length_eq_dist hp
      have hf : s(u,v) ∉ f.edges := heq ▸ (avoids f h g hpath).1
      have hfL : (f.length : ℝ) ≤ L := by
        rw [hs, Walk.length_append, Walk.length_cons] at hpL
        push_cast at hpL
        linarith [Nat.cast_nonneg (α := ℝ) g.length]
      exfalso
      apply noShort ((f.toDeleteEdge _ hf).append (r.toDeleteEdge _ hr))
      simp only [Walk.length_append, Walk.length_transfer, Nat.cast_add]
      linarith

end PathPrinting.Blocks
