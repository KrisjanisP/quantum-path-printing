module

public import PathPrinting.Orient

@[expose] public section
noncomputable section

namespace PathPrinting.Forest
open SimpleGraph GraphFlow

variable {V : Type*} {G : SimpleGraph V} {x y : V}

def orient (N : Flow.Net V G.edgeSet) (y : V)
    (connected : G.edgeSet → V → Bool) (e : G.edgeSet) : Option (V × V) :=
  if connected e y then none
  else if connected e (N.tail e) then some (N.tail e,N.head e)
  else some (N.head e,N.tail e)

theorem orient_correct (hG : G.IsAcyclic) (p : G.Walk x y) (hp : p.IsPath)
    (N : Flow.Net V G.edgeSet) (hN : IsOrientation G N)
    (connected : G.edgeSet → V → Bool) (e : G.edgeSet)
    (hc : connected e y = true ↔ (G.deleteEdges {e.val}).Reachable x y)
    (ht : e.val ∈ p.edges → (connected e (N.tail e) = true ↔
      (G.deleteEdges {e.val}).Reachable x (N.tail e))) :
    (orient N y connected e = none ∧ e.val ∉ p.edges) ∨
      ∃ (u v : V) (l : G.Walk x u) (r : G.Walk v y) (h : G.Adj u v),
        orient N y connected e = some (u,v) ∧ e.val = s(u,v) ∧
        p = l.append (Walk.cons h r) := by
  classical
  by_cases hy : connected e y = true
  · left
    refine ⟨by simp [orient, hy], ?_⟩
    exact fun he => ((sample_on_path hG p hp e).mpr he) (hc.mp hy)
  · right
    have hcut : ¬(G.deleteEdges {e.val}).Reachable x y := fun hr => hy (hc.mpr hr)
    have he := (sample_on_path hG p hp e).mp hcut
    obtain ⟨u,v,l,r,h,heq,hp',hu,hv⟩ := orient_sample hG p hp e hcut
    have hed : s(N.tail e, N.head e) = s(u,v) := (hN e).trans heq
    have hor := (Sym2.mk_eq_mk_iff (p := (N.tail e, N.head e))
      (q := (u,v))).mp hed
    rcases hor with hh | hh
    · have htail : N.tail e = u := congrArg Prod.fst hh
      have hhead : N.head e = v := congrArg Prod.snd hh
      have hb : connected e (N.tail e) = true := (ht he).mpr (htail ▸ hu)
      refine ⟨u,v,l,r,h,?_,heq,hp'⟩
      have hb' : connected e u = true := by simpa [htail] using hb
      simp [orient, hy, htail, hhead, hb']
    · have htail : N.tail e = v := congrArg Prod.fst hh
      have hhead : N.head e = u := congrArg Prod.snd hh
      have hb : connected e (N.tail e) ≠ true := by
        intro hc'
        apply hv
        simpa [htail] using (ht he).mp hc'
      refine ⟨u,v,l,r,h,?_,heq,hp'⟩
      have hb' : connected e v ≠ true := by simpa [htail] using hb
      simp [orient, hy, htail, hhead, hb']

end PathPrinting.Forest
