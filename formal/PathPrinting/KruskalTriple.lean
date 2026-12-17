module

public import PathPrinting.KruskalPath

@[expose] public section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph

variable {V : Type*} {D : SimpleGraph V} {key : Sym2 V → ℕ} {a b c : V}
    {p : (tree D key).Walk a b} {q : (tree D key).Walk b c} {r : (tree D key).Walk c a}
    {e f g : V × V}

private theorem peak_le_max (hi : Set.InjOn key D.edgeSet)
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath)
    (he : Split key p e.1 e.2) (hf : Split key q f.1 f.2) (hg : Split key r g.1 g.2) :
    key s(e.1,e.2) ≤ max (key s(f.1,f.2)) (key s(g.1,g.2)) := by
  by_contra! h
  have hb := (hf.first hi hq).mpr ((le_max_left _ _).trans_lt h)
  have hc := (hg.first hi hr).mpr ((le_max_right _ _).trans_lt h)
  exact (lt_irrefl _) ((he.first hi hp).mp (hb.trans hc).symm)

private theorem opposite (hi : Set.InjOn key D.edgeSet)
    (he : Split key p e.1 e.2) (hf : Split key q f.1 f.2)
    (hk : key s(e.1,e.2) = key s(f.1,f.2)) : e = f.swap := by
  have hs := injective hi (p.edges_subset_edgeSet he.top.1) (q.edges_subset_edgeSet hf.top.1) hk
  rcases Sym2.eq_iff.mp hs with ⟨h₁,_⟩ | h
  · have hb := hf.sides.1
    rw [← hk,← h₁] at hb
    exact (he.sides.2.2 (he.sides.1.trans (hb.symm.trans he.sides.2.1.symm))).elim
  · exact Prod.eq_iff_fst_eq_snd_eq.mpr h

theorem triple (hi : Set.InjOn key D.edgeSet)
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath)
    (he : Split key p e.1 e.2) (hf : Split key q f.1 f.2) (hg : Split key r g.1 g.2) :
    e = f.swap ∨ f = g.swap ∨ g = e.swap := by
  have h₁ := peak_le_max hi hp hq hr he hf hg
  have h₂ := peak_le_max hi hq hr hp hf hg he
  have h₃ := peak_le_max hi hr hp hq hg he hf
  have ht : key s(e.1,e.2) = key s(f.1,f.2) ∨
      key s(f.1,f.2) = key s(g.1,g.2) ∨ key s(g.1,g.2) = key s(e.1,e.2) := by
    omega
  rcases ht with h | h | h
  · exact Or.inl (opposite hi he hf h)
  · exact Or.inr (Or.inl (opposite hi hf hg h))
  · exact Or.inr (Or.inr (opposite hi hg he h))

end PathPrinting.Blocks.Kruskal
